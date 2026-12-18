// Регистрация builtins многочленов и рациональных функций (Шаг 17, коммит 3).
// Алгоритмы — в MPoly.fs / PolyFactor.fs / RatFun.fs; здесь только разбор аргументов.
// Старые poly-add/poly-sub/... на списках коэффициентов (Polynomial.fs, CasBuiltins.fs) сохранены.
module PolyBuiltins

open Types
open Builtins

let private one1 (name: string) (f: LispValue -> LispValue) : string * LispValue =
    builtin name (fun args ->
        match args with
        | [a] -> f a
        | _ -> failwithf "%s: один аргумент" name)

let private two (name: string) (f: LispValue -> LispValue -> LispValue) : string * LispValue =
    builtin name (fun args ->
        match args with
        | [a; b] -> f a b
        | _ -> failwithf "%s: два аргумента" name)

// --- шаг 21i: мост к Groebner.fs (внутреннее представление lib\groebner.lisp: многочлен — список термов (c d e1 … en)) ---
let private gbCoef (v: LispValue) : Groebner.Q =
    match v with
    | LispInteger n -> (n, 1I)
    | LispRational (n, d) -> (n, d)
    | other -> failwithf "groebner-basis-raw: коэффициент — рациональное число, получено %s" (Printer.prettyPrint other)

let private gbInt (v: LispValue) : int =
    match v with
    | LispInteger n -> int n
    | other -> failwithf "groebner-basis-raw: показатель — целое, получено %s" (Printer.prettyPrint other)

let private gbPoly (v: LispValue) : Groebner.Poly =
    match v with
    | LispNil -> [||]
    | LispList terms ->
        terms |> List.map (fun t ->
            match t with
            | LispList (c :: m) -> { Groebner.C = gbCoef c; Groebner.M = m |> List.map gbInt |> Array.ofList }
            | other -> failwithf "groebner-basis-raw: терм (c d e1 … en), получено %s" (Printer.prettyPrint other))
        |> Array.ofList
    | other -> failwithf "groebner-basis-raw: многочлен — список термов, получено %s" (Printer.prettyPrint other)

let private gbToLisp (p: Groebner.Poly) : LispValue =
    if p.Length = 0 then LispNil else
    LispList [ for t in p ->
                 LispList (Numeric.makeRational (fst t.C) (snd t.C) :: [ for e in t.M -> LispInteger (bigint e) ]) ]

let private gbOrder (v: LispValue) : Groebner.Order =
    match v with
    | LispSym s -> Groebner.orderOfName s
    | LispList [ LispSym "block"; LispInteger k ] -> Groebner.Block (int k)
    | other -> failwithf "groebner-basis-raw: порядок — lex, grlex, grevlex или (block k), получено %s" (Printer.prettyPrint other)

// Шаг STEPS.COUNT.1: alist счётчиков шагов для step-count / call-with-step-count
let private stepAlist (e: int64) (b: int64) (m: int64) (w: int64) : LispValue =
    let p (n: string) (v: int64) = LispPair (LispSym n, LispInteger (bigint v))
    LispList [ p "eval" e; p "builtins" b; p "match" m; p "weight" w; p "total" (e + b + m + w) ]

// Шаг STEPS.LIMIT.2: бюджет шагов (Cancel.pushStepLimit) и/или времени; результат (ok v) | (timeout). Устроено как
// call-with-time-limit: внешняя отмена и более ранний внешний бюджет не гасятся, вложенный бюджет не продлевает внешний.
let private stepsTotal () : int64 = Debug.stepEval + Debug.stepBuiltin + Debug.stepMatch + Debug.stepWeight

let private limitArg (who: string) (v: LispValue) : float option =
    match v with
    | LispBool false -> None
    | LispInteger n -> Some (float n)
    | LispFloat f -> Some f
    | LispRational (n, d) -> Some (float n / float d)
    | _ -> failwithf "%s: бюджет — число или #f" who

let private runLimited (who: string) (secs: float option) (steps: float option) (thunk: LispValue) : LispValue =
    Cancel.stepSource <- stepsTotal
    let prevT = secs |> Option.map Cancel.pushDeadline
    let prevS = steps |> Option.map (fun n -> Cancel.pushStepLimit (int64 n))
    let mutable popped = false
    let stop () =
        if popped then false
        else
            popped <- true
            let expired =
                (match prevT with Some p -> Cancel.ownExpired p | None -> false)
                || (match prevS with Some p -> Cancel.ownStepsExpired p | None -> false)
            (match prevT with Some p -> Cancel.popDeadline p | None -> ())
            (match prevS with Some p -> Cancel.popStepLimit p | None -> ())
            expired
    try
        try
            let v = Objects.applyHook thunk []
            if stop () then
                Cancel.clear ()
                LispList [ LispSym "timeout" ]
            else LispList [ LispSym "ok"; v ]
        with
        | :? Cancel.CancelledException ->
            if stop () then
                Cancel.clear ()
                LispList [ LispSym "timeout" ]
            else reraise ()
        | LispError (_, _, LispList [ LispSym "timeout"; _ ]) ->
            if stop () then
                Cancel.clear ()
                LispList [ LispSym "timeout" ]
            else reraise ()
    finally
        if not popped && stop () then Cancel.clear ()

// STEPS.LIMIT.3: то же для бюджета работы (Cancel.pushWorkLimit) и потолка по часам
let private runLimitedWork (secs: float option) (work: float option) (thunk: LispValue) : LispValue =
    Cancel.stepSource <- stepsTotal
    let prevT = secs |> Option.map Cancel.pushDeadline
    let prevW = work |> Option.map (fun n -> Cancel.pushWorkLimit (int64 n))
    let mutable popped = false
    let stop () =
        if popped then false
        else
            popped <- true
            let expired =
                (match prevT with Some p -> Cancel.ownExpired p | None -> false)
                || (match prevW with Some p -> Cancel.ownWorkExpired p | None -> false)
            (match prevT with Some p -> Cancel.popDeadline p | None -> ())
            (match prevW with Some p -> Cancel.popWorkLimit p | None -> ())
            expired
    try
        try
            let v = Objects.applyHook thunk []
            if stop () then
                Cancel.clear ()
                LispList [ LispSym "timeout" ]
            else LispList [ LispSym "ok"; v ]
        with
        | :? Cancel.CancelledException ->
            if stop () then
                Cancel.clear ()
                LispList [ LispSym "timeout" ]
            else reraise ()
        | LispError (_, _, LispList [ LispSym "timeout"; _ ]) ->
            if stop () then
                Cancel.clear ()
                LispList [ LispSym "timeout" ]
            else reraise ()
    finally
        if not popped && stop () then Cancel.clear ()

let all : (string * LispValue) list = [
    // (groebner-basis-raw многочлены порядок стратегия предел) — приведённый базис Грёбнера во внутреннем представлении
    // lib\groebner.lisp (F#-версия Бухбергера, Groebner.fs); стратегия — normal | sugar; предел — число редукций S-пар
    builtin "groebner-basis-raw" (fun args ->
        match args with
        | [LispList ps; ord; LispSym strategy; LispInteger lim] ->
            let polys = ps |> List.map gbPoly
            match Groebner.basis (gbOrder ord) (strategy = "sugar") (int lim) polys with
            | [] -> LispNil
            | g -> LispList (g |> List.map gbToLisp)
        | [LispNil; _; _; _] -> LispNil
        | _ -> failwith "groebner-basis-raw: (groebner-basis-raw многочлены порядок стратегия предел)")

    // Шаг PERF.F1: (li2-complex re im) → пара (re . im) — Li₂(re + i·im), главная ветвь (SolveNum.li2Complex)
    builtin "li2-complex" (fun args ->
        match args with
        | [re; im] ->
            let toF (v: LispValue) =
                match SolveNum.numEval v with
                | Some z when z.Imaginary = 0.0 -> z.Real
                | _ -> failwith "li2-complex: аргументы — вещественные числа"
            let r = SolveNum.li2Complex (System.Numerics.Complex (toF re, toF im))
            LispPair (LispFloat r.Real, LispFloat r.Imaginary)
        | _ -> failwith "li2-complex: (li2-complex re im)")

    // Шаг 21i'' (1): диагностика Грёбнера из Lisp. (rational-bits c) — длина числителя + знаменателя в битах (целое — с единицей
    // знаменателя); (clock-us) — монотонные часы, микросекунды
    one1 "rational-bits" (fun v -> LispInteger (bigint (Rational.ratBits (gbCoef v))))
    builtin "clock-us" (fun _ ->
        LispInteger (bigint (System.Diagnostics.Stopwatch.GetTimestamp() / (System.Diagnostics.Stopwatch.Frequency / 1000000L))))

    // Шаг STEPS.COUNT.1: счётчик шагов (Debug.stepEval/stepBuiltin/stepMatch/stepWeight) — детерминированная мера работы.
    // (step-count) → ((eval . n) (builtins . n) (match . n) (weight . n) (total . n)); total = eval + builtins + match + weight.
    // (step-count-reset!) → #t, обнуляет; (call-with-step-count thunk) → (результат . шаги-alist): счётчики не сбрасываются,
    // шаги — разность до/после (вложенные вызовы и внешний счёт остаются согласованными); при исключении — оно идёт дальше.
    // (cpu-us) — процессорное время процесса (пользователь + ядро, все потоки, включая JIT и сборку мусора), микросекунды
    builtin "cpu-us" (fun _ ->
        LispInteger (bigint (System.Diagnostics.Process.GetCurrentProcess().TotalProcessorTime.Ticks / 10L)))
    builtin "step-count" (fun _ ->
        stepAlist Debug.stepEval Debug.stepBuiltin Debug.stepMatch Debug.stepWeight)
    // (call-with-step-limit шаги thunk) → (ok v) | (timeout): бюджет шагов (step-count total) с прерыванием и долгой операции F#
    // (Грёбнер, факторизация — вес Cancel.workWeight на проверку); (call-with-limits секунды шаги thunk) — оба сразу, любой из них #f.
    // Умолчаний нет: без вызова этих builtin-ов бюджета шагов нет и поведение прежнее.
    builtin "call-with-step-limit" (fun args ->
        match args with
        | [n; thunk] ->
            (match limitArg "call-with-step-limit" n with
             | Some _ as s -> runLimited "call-with-step-limit" None s thunk
             | None -> LispList [ LispSym "ok"; Objects.applyHook thunk [] ])
        | _ -> failwith "call-with-step-limit: (call-with-step-limit шаги thunk)")
    builtin "call-with-limits" (fun args ->
        match args with
        | [t; n; thunk] ->
            runLimited "call-with-limits" (limitArg "call-with-limits" t) (limitArg "call-with-limits" n) thunk
        | _ -> failwith "call-with-limits: (call-with-limits секунды шаги thunk)")
    // STEPS.LIMIT.3: (work-count) — работа: шаги (step-count total) + вес проверок F#-алгебры + умножения коэффициентов MPoly
    // (Cancel.workNow); (call-with-work-limit секунды работа thunk) → (ok v) | (timeout) — бюджет на work-count (долгий together/НОД
    // его расходует и прерывается), секунды — потолок по часам (#f — без него). Бюджет шагов Rubi (call-with-limits) алгебру не считает.
    builtin "work-count" (fun _ ->
        Cancel.stepSource <- stepsTotal
        LispInteger (bigint (Cancel.workNow ())))
    builtin "call-with-work-limit" (fun args ->
        match args with
        | [t; n; thunk] ->
            runLimitedWork (limitArg "call-with-work-limit" t) (limitArg "call-with-work-limit" n) thunk
        | _ -> failwith "call-with-work-limit: (call-with-work-limit секунды работа thunk)")
    builtin "step-count-reset!" (fun _ ->
        Cancel.rebaseStepLimit (stepsTotal ())
        Cancel.rebaseWorkLimit (stepsTotal ())
        Debug.stepEval <- 0L
        Debug.stepBuiltin <- 0L
        Debug.stepMatch <- 0L
        Debug.stepWeight <- 0L
        LispBool true)
    builtin "call-with-step-count" (fun args ->
        match args with
        | [thunk] ->
            let e0, b0, m0, w0 = Debug.stepEval, Debug.stepBuiltin, Debug.stepMatch, Debug.stepWeight
            let v = Objects.applyHook thunk []
            LispPair (v, stepAlist (Debug.stepEval - e0) (Debug.stepBuiltin - b0) (Debug.stepMatch - m0) (Debug.stepWeight - w0))
        | _ -> failwith "call-with-step-count: (call-with-step-count thunk)")

    // (together e) — одна дробь, сокращённая на НОД, числитель и знаменатель раскрыты
    one1 "together" RatFun.together
    // (cancel e) — сокращение дробей без приведения к общему знаменателю
    one1 "cancel" RatFun.cancel
    one1 "numer" RatFun.numer
    one1 "denom" RatFun.denom
    // (apart e x) — простейшие дроби по x над ℚ
    two "apart" RatFun.apart
    two "poly-gcd" RatFun.polyGcd
    two "poly-lcm" RatFun.polyLcm
    builtin "poly-quotient" (fun args ->
        match args with
        | [a; b; x] -> RatFun.polyQuotient a b x
        | _ -> failwith "poly-quotient: три аргумента (a b x)")
    builtin "poly-remainder" (fun args ->
        match args with
        | [a; b; x] -> RatFun.polyRemainder a b x
        | _ -> failwith "poly-remainder: три аргумента (a b x)")
    // (coeff e x n) — коэффициент при x^n
    builtin "coeff" (fun args ->
        match args with
        | [e; x; LispInteger n] when n >= 0I -> RatFun.coeff e x (int n)
        | _ -> failwith "coeff: (coeff e x n), n — неотрицательное целое")
    two "degree" RatFun.degree
    one1 "variables" RatFun.variables
    one1 "sqfree" Factor.sqfreeExpr
    one1 "poly?" (fun e -> LispBool (RatFun.isPoly e))
    two "polynomial?" (fun e x -> LispBool (RatFun.isPolynomialIn e x))
    // Шаг 18: примитивы для solve
    two "subst" SolveNum.subst
    builtin "resultant" (fun args ->
        match args with
        | [p; q; x] -> SolveNum.resultant p q x
        | _ -> failwith "resultant: три аргумента (p q x)")
    two "nroots" SolveNum.nroots
    two "real-roots" SolveNum.realRoots
    one1 "factor-list" SolveNum.factorList
    one1 "eval-num" SolveNum.evalNum
    one1 "num-abs" SolveNum.numAbs
    // SF.HYP: (define-numeric 'голова fn) — численное значение головы для eval-num (fn получает числа, возвращает число или #f)
    builtin "define-numeric" (fun args ->
        match args with
        | [LispSym h; fn] -> SolveNum.numericHooks.[h] <- fn; LispSym h
        | _ -> failwith "define-numeric: (define-numeric 'голова функция)")
    // Шаг 21h: (rat-integrate e x t) — сырой результат Эрмит + ЛРТ: (∫полином, рациональная часть, ((Q S i) ...))
    builtin "rat-integrate" (fun args ->
        match args with
        | [e; x; t] -> RatIntExpr.ratIntegrateRaw e x t
        | _ -> failwith "rat-integrate: три аргумента (e x t)")
    // Шаг 21h: (rat-integrate-log e x t real) — первообразная рациональной функции (Эрмит + ЛРТ + вещественная форма +
    // сумма по корням): выражение (+ полином рациональная-часть члены...); real — #t: пары комплексных корней → атаны
    builtin "rat-integrate-log" (fun args ->
        match args with
        | [e; x; t; real] -> RatIntExpr.ratIntegrateLog e x t (Builtins.isTruthy real)
        | _ -> failwith "rat-integrate-log: четыре аргумента (e x t real)")
    // Шаг 21h: (root-sum 't Q E) — Σ E по корням t многочлена Q (каноническая форма); в языке — rootsum(E, t, Q)
    builtin "root-sum" (fun args ->
        match args with
        | [LispSym _ as t; q; e] -> Simplify.simplify (LispList [LispSym "root-sum"; t; q; e])
        | _ -> failwith "root-sum: (root-sum 't Q E) — первый аргумент символ, три аргумента")
    one1 "string->symbol" (fun s ->
        match s with
        | LispStr name -> LispSym name
        | v -> Printer.expectError "string->symbol" 1 "ожидалась строка" v)
]
