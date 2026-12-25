// Подшаг 22.4: флаг отмены вычисления (таймаут, отмена запроса клиентом MCP, предел памяти).
// Флаг поднимает сторож из другого потока (McpHost); интерпретатор и долгие циклы алгебры проверяют его в дешёвых местах —
// одно чтение статического поля:
//   * Debug.checkStack — каждый нехвостовой вызов Lisp-функции и каждый уровень рекурсии упрощателя (Simplify);
//   * трамплин хвостовых вызовов (Compiler.runBody) — бесконечный хвостовой цикл;
//   * алгебра на F#: внешняя итерация Бухбергера и шаг редукции (Groebner), перебор комбинаций факторизации (UniFactor),
//     попытки подстановок многомерной факторизации (PolyFactor).
// Флаг «липкий»: остаётся поднятым до конца запроса (опускает его владелец — сторож McpHost/AgentApi), поэтому исключение,
// проглоченное где-то catch-all кодом F# или Lisp, возникает снова на следующей проверке. Lisp-форма try исключение отмены
// не перехватывает, unwind-protect выполняет очистку с временно опущенным флагом (suspended) — assuming восстанавливает декларации.
module Cancel

open System.Threading

// Исключение прерывания; Message — «Прервано: причина»
type CancelledException(reason: string) =
    inherit System.Exception("Прервано: " + reason)
    member _.Reason = reason

// Поднят ли флаг (читается в горячем пути — обычное поле; пишет поток сторожа).
// Замечание ревью WASM.1): без Volatile.Write(&поле) — адрес модульного поля, встроенный компилятором в другую
// сборку (Release), ссылается на служебный тип <StartupCode$Cas-Algebra>.$Cas.Algebra с неверно разбитым именем:
// «Could not load type» в Release и WASM. Порядок «причина, затем флаг» держит Thread.MemoryBarrier.
let mutable requested : bool = false

// Причина прерывания («таймаут 60 с», «запрос отменён клиентом», «превышен предел памяти ...»)
let mutable reason : string = ""

// Бюджет времени (call-with-time-limit): дедлайн вместо таймера на другом потоке. В WASM колбэк
// System.Threading.Timer не выполняется, пока интерпретатор синхронно занят, поэтому бюджет там не срабатывал
// и вычисление висело навсегда. Дедлайн читают те же дешёвые проверки, что и флаг отмены.
let mutable deadlineTicks : int64 = 0L
let mutable deadlineReason : string = ""
let mutable tickCounter : int = 0

// Поставить бюджет на seconds. Действует более ранний из двух дедлайнов: вложенный бюджет не продлевает внешний
// (замечание ревью WASM.1: внешний 0,5 с с внутренним 10 с шёл 10 с). Возвращает (прежний дедлайн, прежняя
// причина, свой дедлайн) — для popDeadline и ownExpired
let pushDeadline (seconds: float) : int64 * string * int64 =
    let prev = deadlineTicks
    let prevReason = deadlineReason
    let own = System.Diagnostics.Stopwatch.GetTimestamp() + int64 (max 0.0 seconds * float System.Diagnostics.Stopwatch.Frequency)
    if prev = 0L || own < prev then
        deadlineReason <- sprintf "бюджет времени %g с" seconds
        deadlineTicks <- own
    (prev, prevReason, own)

// Бюджет шагов (STEPS.LIMIT.2): второй «дедлайн» — граница на счётчике шагов. Источник счётчика (Debug.step*, живёт в
// Lisp.Core) подставляет Lisp.Core через stepSource; workSteps — вес проверок F#-алгебры (Cancel.checkWork), чтобы долгая
// операция без вызовов Lisp тоже расходовала бюджет. stepLimit = Int64.MaxValue — бюджета нет. Проверяется там же, где
// дедлайн, — раз в 64 проверки (шаги растут быстро, задержка ≈ десятки вызовов). Вложенный бюджет не продлевает внешний.
let mutable stepSource : unit -> int64 = fun () -> 0L
let mutable workSteps : int64 = 0L
let mutable stepLimit : int64 = System.Int64.MaxValue
let mutable stepLimitReason : string = ""

// Вес одной проверки в F#-алгебре (Грёбнер: шаг редукции; факторизация: кандидат/подстановка)
let workWeight : int64 = 1000L

let stepsNow () : int64 = stepSource () + workSteps

// Поставить бюджет на n шагов от текущего счёта. Возвращает (прежняя граница, прежняя причина, своя граница)
let pushStepLimit (n: int64) : int64 * string * int64 =
    let prev = stepLimit
    let prevReason = stepLimitReason
    let own = stepsNow () + max 0L n
    if own < prev then
        stepLimit <- own
        stepLimitReason <- sprintf "бюджет шагов %d" n
    (prev, prevReason, own)

let popStepLimit (prev: int64, prevReason: string, _own: int64) : unit =
    stepLimit <- prev
    stepLimitReason <- (if prev = System.Int64.MaxValue then "" else prevReason)

let ownStepsExpired (_prev: int64, _prevReason: string, own: int64) : bool = stepsNow () >= own

// step-count-reset! обнуляет счётчик: сдвинуть границу, чтобы бюджет остался прежним
let rebaseStepLimit (removed: int64) : unit =
    if stepLimit <> System.Int64.MaxValue then stepLimit <- stepLimit - removed

// Бюджет работы (STEPS.LIMIT.3): шаги + работа алгебры F# (algWork — единицы UniFactor/Expand, × algWeight; mulWork — MPoly, ниже).
// Шаговый бюджет Rubi (stepLimit) алгебру не считает (шаг CHECKWORK), бюджеты каскада integrate — считают: иначе долгий
// together/НОД внутри ступени не расходует её бюджет и держит часы (research/integration-suites/steps-limit-3.md).
// workLimit = Int64.MaxValue — бюджета нет. Вложенный бюджет не продлевает внешний.
let mutable algWork : int64 = 0L
let mutable workLimit : int64 = System.Int64.MaxValue
let mutable workLimitReason : string = ""

// Вес одного умножения коэффициентов в шагах: ≈ 4 мкс на умножение (together 8, НОД 2,2, rat-integrate-log 4,0) / ≈ 0,09 мкс
// на шаг типичной задачи каскада (steps-limit-3.md)
let algWeight : int64 = 45L

// STEPS.LIMIT.4: умножение коэффициентов MPoly учитывается сразу в шагах и по размеру операндов (mulWork), а не единым весом algWeight:
// на задачах с малыми коэффициентами (Риш/структура тригонометрии: 3–5 млн умножений за 1–2 с, время почти целиком в шагах
// вычислителя ≈ 0,07 мкс) вес 45 завышал работу в 10–20 раз, и стадия сдавалась в 3–4 раза раньше срока (113 потерянных
// сертификатов неэлементарности, research/integration-suites/steps-limit-4.md). Стоимость умножения в ℚ растёт с длиной чисел:
// 1 шаг + 1 шаг на 16 бит суммарной длины числителей и знаменателей обоих сомножителей (малые — ≈ 1–5 шагов, 200 бит — ≈ 13).
let mutable mulWork : int64 = 0L

let workNow () : int64 = stepsNow () + algWork * algWeight + mulWork

// Учёт работы алгебры: единицы по 45 шагов (UniFactor, Expand) и умножение коэффициентов MPoly по длине операндов (в битах)
let chargeAlgN (n: int64) : unit = algWork <- algWork + n
let chargeMulBits (bits: int64) : unit = mulWork <- mulWork + 1L + (bits >>> 4)
// FS.WORK: сложение рациональных (ratAdd = умножения + НОД, по длине квадратично): w — суммарная длина в 64-битных словах, цена w²/32
let chargeAddBits (bits: int64) : unit =
    let w = bits >>> 6
    if w > 5L then mulWork <- mulWork + ((w * w) >>> 5)

let pushWorkLimit (n: int64) : int64 * string * int64 =
    let prev = workLimit
    let prevReason = workLimitReason
    let own = workNow () + max 0L n
    if own < prev then
        workLimit <- own
        workLimitReason <- sprintf "бюджет работы %d" n
    (prev, prevReason, own)

let popWorkLimit (prev: int64, prevReason: string, _own: int64) : unit =
    workLimit <- prev
    workLimitReason <- (if prev = System.Int64.MaxValue then "" else prevReason)

let ownWorkExpired (_prev: int64, _prevReason: string, own: int64) : bool = workNow () >= own

let rebaseWorkLimit (removed: int64) : unit =
    if workLimit <> System.Int64.MaxValue then workLimit <- workLimit - removed

let popDeadline (prev: int64, prevReason: string, _own: int64) : unit =
    deadlineTicks <- prev
    deadlineReason <- (if prev = 0L then "" else prevReason)

// Истёк ли СВОЙ бюджет вызова (а не внешний, более ранний)
let ownExpired (_prev: int64, _prevReason: string, own: int64) : bool =
    System.Diagnostics.Stopwatch.GetTimestamp() >= own

// Поднять флаг (из любого потока)
let request (why: string) : unit =
    reason <- why
    Thread.MemoryBarrier()
    requested <- true
    Thread.MemoryBarrier()

let clear () : unit =
    requested <- false
    Thread.MemoryBarrier()

// Редкий путь: бросить исключение (отдельная функция — проверка check остаётся маленькой и встраивается)
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let throwCancelled () : unit = raise (CancelledException reason)

// Редкий путь проверки дедлайна — отдельной функцией (check остаётся маленькой)
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let checkDeadline () : unit =
    tickCounter <- tickCounter + 1
    if tickCounter &&& 63 = 0 then
        if deadlineTicks <> 0L && System.Diagnostics.Stopwatch.GetTimestamp() >= deadlineTicks then
            request deadlineReason
            throwCancelled ()
        if stepLimit <> System.Int64.MaxValue && stepsNow () >= stepLimit then
            request stepLimitReason
            throwCancelled ()
        if workLimit <> System.Int64.MaxValue && workNow () >= workLimit then
            request workLimitReason
            throwCancelled ()

// Проверка: флаг поднят или истёк бюджет — CancelledException. Дедлайн смотрим не на каждом вызове
// (Stopwatch.GetTimestamp ≈ 20 нс), а раз в 64 проверки — задержка реакции остаётся микроскопической.
let inline check () : unit =
    if requested then throwCancelled ()
    elif deadlineTicks <> 0L || stepLimit <> System.Int64.MaxValue || workLimit <> System.Int64.MaxValue then checkDeadline ()

// FS.WORK: немедленная проверка (без счётчика «раз в 64») — для операций над длинными числами: одно сложение/умножение
// дробей в тысячи бит длится миллисекунды, а check() в мономиальных циклах попадает на сверку бюджета раз в 64 вызова —
// бюджет проскакивался в десятки раз (rat-integrate-log, blake/1308: лимит 24 млн, остановка на 245 млн)
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let checkNow () : unit =
    if requested then throwCancelled ()
    if deadlineTicks <> 0L && System.Diagnostics.Stopwatch.GetTimestamp() >= deadlineTicks then
        request deadlineReason
        throwCancelled ()
    if stepLimit <> System.Int64.MaxValue && stepsNow () >= stepLimit then
        request stepLimitReason
        throwCancelled ()
    if workLimit <> System.Int64.MaxValue && workNow () >= workLimit then
        request workLimitReason
        throwCancelled ()

// bits — суммарная длина операндов: от 1024 бит проверка немедленная
let inline checkBits (bits: int64) : unit =
    if bits >= 1024L then checkNow ()

// Проверка из F#-алгебры: то же + вес работы в счёт бюджета шагов (учитывается только при активном бюджете шагов)
let inline checkWork () : unit =
    if stepLimit <> System.Int64.MaxValue then workSteps <- workSteps + workWeight
    check ()

// FS.WORK: учёт работы модулярных циклов (НОД Зиппеля/Брауна над Z_p, ModGcd/Zippel/ModArith) — они не проходят через
// умножения коэффициентов MPoly (mulWork), и вызов в 585 переменных считал 21 с при 0,6 млн работы без единой проверки
// бюджета. n — число элементарных операций над Z_p (умножение с взятием остатка ≈ 3–5 нс); 8 операций = 1 шаг работы
// (≈ 0,04 мкс в единицах int-work-per-second — ≈ 24 млн/с), плюс проверка отмены/бюджета на каждом вызове.
let inline chargeOps (n: int64) : unit =
    mulWork <- mulWork + 1L + (n >>> 4)
    check ()

// Выполнить f с временно опущенным флагом (очистка после прерывания: unwind-protect, конец перехвата print);
// флаг, поднятый до входа, восстанавливается. Бюджет на время очистки тоже снимается — иначе очистка
// сразу прервётся истёкшим дедлайном.
let suspended (f: unit -> 'a) : 'a =
    let was = requested
    let wasDeadline = deadlineTicks
    if was then requested <- false
    let wasSteps = stepLimit
    let wasWork = workLimit
    deadlineTicks <- 0L
    stepLimit <- System.Int64.MaxValue
    workLimit <- System.Int64.MaxValue
    try f ()
    finally
        deadlineTicks <- wasDeadline
        stepLimit <- wasSteps
        workLimit <- wasWork
        if was then requested <- true
