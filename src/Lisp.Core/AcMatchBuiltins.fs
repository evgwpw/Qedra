// Шаг MATCH.FS: ядро AC-сопоставителя (lib/match.lisp: ac-tick … ac-try) на F#. Тот же алгоритм и тот же порядок перебора,
// что у Lisp-эталона (флаг match::*ac-native* #f включает старый путь для сравнения).
//   (ac-native-ok? ip)                              → #t, если скомпилированный образец ip понятен F#-ядру (нет узлов NV — голова-переменная)
//   (ac-search-native ip ne ctx on-solution id-skip) → результат: первый истинный результат (on-solution b), иначе #f
//        ip — скомпилированный образец (ac-compile), ne — нормализованное выражение, ctx — вектор #(счётчик лимит превышен? ident explicit),
//        читается и пишется (счётчик, флаг превышения); on-solution — Lisp-функция от привязок ((имя значение) ...) (последняя первой),
//        зовётся только на полном решении; #f — искать дальше; id-skip — значение match::ac-id-skip
//   (ac-native-group-used)                          → признак «решение получено групповой привязкой» последнего поиска (ac-group-used)
// Скомпилированный образец разбирается в дерево F# один раз и кэшируется по ссылке на объект ip (ConditionalWeakTable).
module AcMatchBuiltins

open System.Runtime.CompilerServices
open Types
open Builtins
open Numeric

type MNode =
    | NK of LispValue
    | NV of name: string * opt: bool
    | NN of head: LispValue * args: MNode[]
    | NA of op: string * fixedItems: MNode list * seg: string
    | NBad

type Ctx(count: int64, limit: double, exceeded: bool, ident: bool, expl: bool, idSkip: bool, one: bool) =
    member val Count = count with get, set
    member val Exceeded = exceeded with get, set
    member _.Limit = limit
    member _.Ident = ident
    member _.Expl = expl
    member _.IdSkip = idSkip
    member _.One = one

type K = (string * LispValue) list -> LispValue

let private fls = LispBool false
let mutable private groupUsed = false

// --- разбор ip ---
exception private BadIp

let private symName (v: LispValue) : string =
    match v with
    | LispSym s -> s
    | _ -> raise BadIp

let private listOf (v: LispValue) : LispValue list =
    match v with
    | LispList xs -> xs
    | LispNil -> []
    | _ -> raise BadIp

let rec private parse (ip: LispValue) : MNode =
    match ip with
    | LispList (LispSym "K" :: [ x ]) -> NK x
    | LispList [ LispSym "V"; n; o ] -> NV (symName n, (match o with LispBool true -> true | _ -> false))
    | LispList (LispSym "N" :: head :: args) -> NN (head, args |> List.map parse |> Array.ofList)
    | LispList [ LispSym "A"; op; fixedItems; seg ] ->
        let s = match seg with LispBool false -> null | LispSym n -> n | _ -> raise BadIp
        NA (symName op, listOf fixedItems |> List.map parse, s)
    | _ -> raise BadIp

let private table = ConditionalWeakTable<LispValue, MNode>()

let private nodeOf (ip: LispValue) : MNode =
    match table.TryGetValue ip with
    | true, n -> n
    | _ ->
        let n = try parse ip with BadIp -> NBad
        table.AddOrUpdate (ip, n)
        n

// --- ядро ---
let inline private tick (c: Ctx) : bool =
    c.Count <- c.Count + 1L
    Debug.stepMatch <- Debug.stepMatch + 1L     // STEPS.COUNT.1: общий счётчик тиков сопоставителя
    if float c.Count > c.Limit then c.Exceeded <- true
    not c.Exceeded

let private bind (name: string) (v: LispValue) (binds: (string * LispValue) list) (k: K) : LispValue =
    let mutable l = binds
    let mutable found = false
    let mutable same = false
    while not found && not l.IsEmpty do
        let (n, x) = l.Head
        if System.String.Equals (n, name) then
            found <- true
            same <- structEqual x v
        else l <- l.Tail
    if found then (if same then k binds else fls)
    else k ((name, v) :: binds)

let private build (op: string) (items: LispValue list) : LispValue =
    match items with
    | [] -> if op = "+" then LispInteger 0I else LispInteger 1I
    | [ x ] -> x
    | _ -> LispList (LispSym op :: items)

let inline private skippable (c: Ctx) (node: MNode) (op: string) : bool =
    match node with
    // явная разметка — семантика источника: без аргумента только необязательная (см. lib/match.lisp ac-skippable?)
    | NV (_, opt) -> if c.Expl then opt else c.Ident
    | _ -> false

// MATCH.ONE: точная семантика OneIdentity для вырожденного узла +/* (один аргумент выражения):
// взять его может одна переменная образца, остальные обязаны быть необязательными (?x.) — см. lib/match.lisp
let inline private nodeOptional (node: MNode) : bool =
    match node with
    | NV (_, opt) -> opt
    | _ -> false

let private oneOk (c: Ctx) (op: string) (fixedItems: MNode list) (e: LispValue) : bool =
    if not c.One then true
    else
        match e with
        | LispList (LispSym h :: _) when h = op -> true
        | _ ->
            let n = List.length fixedItems
            n <= 1 || (fixedItems |> List.filter nodeOptional |> List.length) >= n - 1

// MATCH.FLAT: может ли образец p взять значение-группу (op …) — см. lib/match.lisp ac-flat-can?
let private flatCan (c: Ctx) (p: MNode) : bool =
    c.Expl
    && (match p with
        | NV _ | NA _ -> true
        | NN (LispSym "^", args) -> args.Length = 2 && skippable c args.[1] "^"
        | _ -> false)

// TIME.AC: может ли образец p (аргумент узла op) совпасть со значением-группой (op g1 … gm), m ≥ 2, — надмножество
// по форме (истина при сомнении), чтобы отсекать только заведомо пустые ветви: решения и их порядок прежние.
// Переменная — да; AC-узел той же операции — да; AC-узел другой операции op2 видит группу одним аргументом: его
// берёт один образец (способный взять (op …)), остальные — необязательные (пропуск), либо сегментная; степень
// (^ B ?r.) — через B (единица показателя, mtDegOne); константа и прочие узлы — нет. Нужен явный режим (flatCan).
// То же в lib/match.lisp ac-group-can?.
let rec private valCan (op: string) (p: MNode) : bool =
    match p with
    | NV _ | NBad -> true
    | NK x -> (match x with LispList (LispSym h :: _) -> h = op | _ -> false)
    | NN (LispSym "^", [| b; NV (_, true) |]) -> valCan op b
    | NN _ -> false
    | NA (op2, fixedItems, seg) ->
        op2 = op
        || (if isNull seg then
                fixedItems |> List.exists (fun f ->
                    valCan op f && fixedItems |> List.forall (fun g -> obj.ReferenceEquals (g, f) || nodeOptional g))
            else fixedItems |> List.forall nodeOptional)

let private groupCan (c: Ctx) (op: string) (p: MNode) : bool =
    flatCan c p
    && (not c.Ident
        || (match p with
            | NN (_, [| b; _ |]) -> valCan op b
            | _ -> valCan op p))

// все выборки по k элементов из items (n — их число) в порядке аргументов; f выбранные остальные — истина останавливает
let rec private eachChoice (c: Ctx) (items: LispValue list) (n: int) (k: int) (chosen: LispValue list) (rest: LispValue list)
                           (f: LispValue list -> LispValue list -> LispValue) : LispValue =
    if c.Exceeded then fls
    elif k = 0 then f (List.rev chosen) (List.append (List.rev rest) items)
    elif n < k then fls
    else
        match items with
        | [] -> fls
        | h :: t ->
            let r = eachChoice c t (n - 1) (k - 1) (h :: chosen) rest f
            if isTruthy r || c.Exceeded then r else eachChoice c t (n - 1) k chosen (h :: rest) f

// выборки из items, равные по порядку списку target (подпоследовательности), в порядке eachChoice: сначала «взять», затем «пропустить»
let rec private eachChoiceEq (c: Ctx) (items: LispValue list) (target: LispValue list) (chosen: LispValue list) (rest: LispValue list)
                             (f: LispValue list -> LispValue list -> LispValue) : LispValue =
    if c.Exceeded then fls
    else
        match target, items with
        | [], _ -> f (List.rev chosen) (List.append (List.rev rest) items)
        | _, [] -> fls
        | t :: tt, h :: hs ->
            let r = if structEqual h t then eachChoiceEq c hs tt (h :: chosen) rest f else fls
            if isTruthy r || c.Exceeded then r else eachChoiceEq c hs target chosen (h :: rest) f

let rec private mt (c: Ctx)(ip: MNode) (e: LispValue) (binds: (string * LispValue) list) (k: K) : LispValue =
    if not (tick c) then fls
    else
        match ip with
        | NK x -> if structEqual x e then k binds else fls
        | NV (n, _) -> bind n e binds k
        | NN (head, args) ->
            match e with
            | LispList (h :: t) when structEqual h head ->
                let r = if args.Length = t.Length then mtSeq c args 0 t binds k else fls
                if isTruthy r || c.Exceeded then r
                else
                    let r2 = mtRecipPow c head args e binds k
                    if isTruthy r2 || c.Exceeded then r2 else mtDegOne c head args e binds k
            | _ -> mtDegOne c head args e binds k
        | NA (op, fixedItems, seg) -> mtAc c op fixedItems seg e binds k
        | NBad -> fls

// RUBI.FF.6: единица степени — образец (^ P ?n.) при ?n = 1 даёт P^1, а P^1 в языке правил сворачивается
// в P, поэтому P сравнивается с e целиком (для e-степени — только когда P сам степень: образец
// (F^(g(e+fx)))^n. правил 2.2/3.5 против формы F^(c+dx) при n = 1). См. lib/match.lisp, ветка ac-mt.
and private mtDegOne (c: Ctx) (head: LispValue) (args: MNode[]) (e: LispValue) binds (k: K) : LispValue =
    if c.Ident && (match head with LispSym "^" -> true | _ -> false) && args.Length = 2
       && skippable c args.[1] "^"
       && (match e with
           | LispList (LispSym "^" :: _) -> (match args.[0] with NN (LispSym "^", _) | NA ("+", _, _) -> true | _ -> false)
           | _ -> true)
    then mtSeq c args 0 [ e; LispInteger 1I ] binds k
    else fls

// RUBI.TRIG.4: образец (^ (^ B -1) E) и (^ (* ?d. (^ B -1)) E) — запись `Csc[u]^n_` в форме ядра (csc u = sin(u)^-1) —
// сопоставляется со степенью (^ T m): B с T, E с -m (?d. — с 1). Запасной путь, после обычного разбора; см. lib/match.lisp ac-recip-pow
and private mtRecipPow (c: Ctx) (head: LispValue) (args: MNode[]) (e: LispValue) binds (k: K) : LispValue =
    match head, args, e with
    | LispSym "^", [| baseN; expN |], LispList [ LispSym "^"; t; m ] ->
        let isM1 (n: MNode) = (match n with NK (LispInteger v) when v = -1I -> true | _ -> false)
        let rb =
            match baseN with
            | NN (LispSym "^", [| b; one |]) when isM1 one -> Some (b, null)
            | NA ("*", [ NV (d, true); NN (LispSym "^", [| b; one |]) ], null) when isM1 one -> Some (b, d)
            | NA ("*", [ NN (LispSym "^", [| b; one |]); NV (d, true) ], null) when isM1 one -> Some (b, d)
            | _ -> None
        match rb with
        | None -> fls
        | Some (b, d) ->
            let neg =
                if isNumber m then sub (LispInteger 0I) m
                else
                    match m with
                    | LispList [ LispSym "*"; LispInteger v; q ] when v = -1I -> q
                    | _ -> LispList [ LispSym "*"; LispInteger -1I; m ]
            mt c b t binds (fun b1 ->
                let withD (k2: K) = if isNull d then k2 b1 else bind d (LispInteger 1I) b1 k2
                withD (fun b2 -> mt c expN neg b2 k))
    | _ -> fls

and private mtSeq (c: Ctx) (args: MNode[]) (i: int) (es: LispValue list) binds (k: K) : LispValue =
    if i >= args.Length then k binds
    else
        match es with
        | e :: rest -> mt c args.[i] e binds (fun b -> mtSeq c args (i + 1) rest b k)
        | [] -> fls

and private mtAc (c: Ctx) (op: string) (fixedItems: MNode list) (seg: string) (e: LispValue) binds (k: K) : LispValue =
    let items =
        match e with
        | LispList (LispSym h :: t) when h = op -> t
        | _ -> [ e ]
    let nitems = List.length items
    let nfixed = List.length fixedItems
    let bad =
        (not (oneOk c op fixedItems e))
        || (if c.Ident then
                nitems < (fixedItems |> List.filter (fun f -> not (skippable c f op)) |> List.length)
                || (isNull seg && nitems > nfixed && not (fixedItems |> List.exists (flatCan c)))
            elif not (isNull seg) then nitems < nfixed
            else nitems <> nfixed)
    if bad then fls else fixedF c op fixedItems items seg binds k

and private bindIdent (c: Ctx) (op: string) (fixedItems: MNode list) (seg: string) binds (k: K) : LispValue =
    match fixedItems with
    | [] -> if not (isNull seg) then bind seg (build op []) binds k else k binds
    | f :: rest ->
        if skippable c f op then
            match f with
            | NV (n, _) -> bind n (build op []) binds (fun b -> bindIdent c op rest seg b k)
            | _ -> fls
        else fls

// FLAT.COST: уже связанная переменная узла сравнивается первой (как константа). Иначе при общем Flat каждый образец
// узла перед ней перебирал одиночные аргументы и группы, а связанная отвергала почти всё в конце (образец 1.1.1.2 #40
// (a+b u)^m (c+d u)^n: второй множитель после выбора u — ~110 тиков на кандидата, 17 тыс. на задачу, предел 10 тыс.).
// Множество решений и их порядок прежние: значение связанной задано, остальные образцы получают те же остатки.
// Условия переноса: связанная не с единицей операции (0 в +, 1 в *: та совпадает вырождением в хвосте, bindIdent);
// образцы, через которые она переносится, не могут выродиться — либо режим движка (IdSkip без One: вырождение в любом
// месте, trySkip). Иначе вырождение только в хвосте, и перенос дал бы новое решение. То же в lib/match.lisp ac-bound-first.
and private boundFirst (c: Ctx) (op: string) (fixedItems: MNode list) binds : MNode list =
    match fixedItems with
    | [] | [ _ ] -> fixedItems
    | first :: _ ->
        let unit = build op []
        let isBound (f: MNode) =
            match f with
            | NV (n, _) ->
                binds |> List.exists (fun (m: string, v) -> System.String.Equals (m, n) && not (structEqual v unit))
            | _ -> false
        if isBound first then fixedItems
        else
            match List.tryFindIndex isBound fixedItems with
            | Some i when c.Expl || (c.IdSkip && not c.One)
                          || (fixedItems |> List.take i |> List.forall (fun f -> not (skippable c f op))) ->
                (List.item i fixedItems) :: (List.removeAt i fixedItems)
            | _ -> fixedItems

and private fixedF (c: Ctx) (op: string) (fixedItems0: MNode list) (items: LispValue list) (seg: string) binds (k: K) : LispValue =
    let fixedItems = if items.IsEmpty then fixedItems0 else boundFirst c op fixedItems0 binds
    match fixedItems with
    | [] ->
        if not (isNull seg) then bind seg (build op items) binds k
        elif items.IsEmpty then k binds
        else fls
    | f :: rest ->
        if items.IsEmpty && c.Ident then
            if fixedItems |> List.forall (fun x -> skippable c x op) then bindIdent c op fixedItems seg binds k else fls
        elif (not c.Ident) && List.length items < List.length fixedItems then fls
        // TIME.AC: без сегментной переменной каждый образец берёт ≤ 1 аргумента, если группу не может взять ни один
        // (groupCan — надмножество): лишних аргументов не разобрать, ветвь пуста (раньше — перебор до отказа)
        elif isNull seg && c.Expl && List.length items > List.length fixedItems
             && not (fixedItems |> List.exists (groupCan c op)) then fls
        else tryF c op f rest [] items items seg binds k

// before — уже перебранные аргументы (в обратном порядке), after — ещё не перебранные, all — все аргументы узла
and private tryF (c: Ctx) (op: string) (p: MNode) (rest: MNode list) (before0: LispValue list) (after0: LispValue list)
                 (all: LispValue list) (seg: string) binds (k: K) : LispValue =
    let mutable before = before0
    let mutable after = after0
    let mutable result = fls
    let mutable fin = false
    while not fin do
        match after with
        | [] ->
            let r = trySkip c op p rest before seg binds k
            result <- (if isTruthy r then r else tryGroup c op p rest all seg binds k)
            fin <- true
        | a :: tl ->
            if List.exists (fun x -> structEqual a x) before then after <- tl
            else
                let bf = before
                let r = mt c p a binds (fun b -> fixedF c op rest (List.append (List.rev bf) tl) seg b k)
                if isTruthy r then
                    result <- r
                    fin <- true
                elif c.Exceeded then
                    result <- fls
                    fin <- true
                else
                    before <- a :: before
                    after <- tl
    result

and private trySkip (c: Ctx) (op: string) (p: MNode) (rest: MNode list) (before: LispValue list) (seg: string) binds (k: K) : LispValue =
    match p with
    // FLAT.COST: при явной разметке пропуск необязательной — всегда (Default Optional у источника в любом месте)
    | NV (n, opt) when (c.IdSkip || c.Expl) && not c.Exceeded && (if c.One then opt else skippable c p op) ->
        bind n (build op []) binds (fun b -> fixedF c op rest (List.rev before) seg b k)
    | _ -> fls

// MATCH.FLAT: образец p берёт группу из m ≥ 2 аргументов (размеры по возрастанию, затем по порядку аргументов);
// остальные образцы узла и сегментная переменная получают остаток. См. lib/match.lisp ac-try-group
and private tryGroup (c: Ctx) (op: string) (p: MNode) (rest: MNode list) (all: LispValue list) (seg: string) binds (k: K) : LispValue =
    // TIME.AC: groupCan вместо flatCan — образец, который по форме не совпадёт ни с одной группой, перебор групп не начинает
    if groupCan c op p && (match all with _ :: _ :: _ -> true | _ -> false) && not c.Exceeded then
        // каждому образцу остатка, кроме необязательной переменной, нужен свой аргумент (как в lib/match.lisp)
        let need = rest |> List.filter (fun f -> not (nodeOptional f)) |> List.length
        let n = List.length all
        // TIME.AC: без сегментной переменной и без образца остатка, способного взять группу, остаток берёт ≤ |rest|
        // аргументов — группы меньше n − |rest| не перебираются (они отвергались остатком; порядок прочих прежний)
        let kmin =
            if isNull seg && not (rest |> List.exists (groupCan c op)) then max 2 (n - List.length rest)
            else 2
        let kmax = n - need
        // FLAT.COST: связанная переменная совпадёт только с группой, равной её значению (op t1 … tm): перебираются лишь
        // выборки размера m, равные (t1 … tm) по порядку, в том же порядке, что у eachChoice (см. lib/match.lisp)
        let target =
            match p with
            | NV (nm, _) ->
                match binds |> List.tryFind (fun (x: string, _) -> System.String.Equals (x, nm)) with
                | Some (_, LispList (LispSym h :: ts)) when h = op -> Some ts
                | Some _ -> Some []
                | None -> None
            | _ -> None
        let mutable m = kmin
        let mutable result = fls
        let mutable fin = false
        while not fin && m <= kmax && not c.Exceeded do
            let choose f =
                match target with
                | None -> eachChoice c all n m [] [] f
                | Some ts -> if List.length ts = m then eachChoiceEq c all ts [] [] f else fls
            let r =
                choose (fun grp left ->
                    mt c p (build op grp) binds (fun b ->
                        fixedF c op rest left seg b (fun b2 ->
                            let r2 = k b2
                            if isTruthy r2 then groupUsed <- true
                            r2)))
            if isTruthy r then
                result <- r
                fin <- true
            else m <- m + 1
        result
    else fls

let private toLimit (v: LispValue) : double =
    match v with
    | LispInteger _ | LispRational _ | LispFloat _ -> toDouble v
    | _ -> failwith "ac-search-native: лимит — число"

let all : (string * LispValue) list = [
    builtin "ac-native-ok?" (fun args ->
        match args with
        | [ ip ] -> LispBool (match nodeOf ip with NBad -> false | _ -> true)
        | _ -> failwith "ac-native-ok?: (ac-native-ok? ip)")
    builtin "ac-native-group-used" (fun args ->
        match args with
        | [] -> LispBool groupUsed
        | _ -> failwith "ac-native-group-used: без аргументов")
    builtin "ac-search-native" (fun args ->
        match args with
        | [ ip; ne; LispVector ctx; onSol; idSkip ] ->
            let node = nodeOf ip
            if (match node with NBad -> true | _ -> false) then failwith "ac-search-native: образец с головой-переменной не поддерживается (ac-native-ok?)"
            let count = match ctx.[0] with LispInteger n -> int64 n | _ -> failwith "ac-search-native: ctx[0] — целое"
            let c = Ctx (count, toLimit ctx.[1], isTruthy ctx.[2], isTruthy ctx.[3], isTruthy ctx.[4], isTruthy idSkip,
                         (ctx.Length > 5 && isTruthy ctx.[5]))
            groupUsed <- false
            let k : K =
                fun binds ->
                    ctx.[0] <- LispInteger (System.Numerics.BigInteger c.Count)
                    ctx.[2] <- LispBool c.Exceeded
                    ListBuiltins.apply1 onSol (LispList [ for (n, v) in binds -> LispList [ LispSym n; v ] ])
            try
                mt c node ne [] k
            finally
                ctx.[0] <- LispInteger (System.Numerics.BigInteger c.Count)
                ctx.[2] <- LispBool c.Exceeded
        | _ -> failwith "ac-search-native: (ac-search-native ip ne ctx on-solution id-skip)")
]
