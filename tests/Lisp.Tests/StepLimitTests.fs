// Шаг STEPS.LIMIT.2: бюджет шагов в Cancel (второй «дедлайн» на счётчике шагов) и builtin call-with-step-limit /
// call-with-limits: прерывание бесконечного цикла Lisp и долгой алгебры F# (перебор подмножеств факторизации),
// вложенность (внутренний бюджет не продлевает внешний), без бюджета — поведение прежнее.
// Тесты Lisp.Tests идут последовательно (xunit.runner.json), поэтому глобальное состояние Cancel безопасно.
module StepLimitTests

open System.Numerics
open System.Text.Json
open Xunit

let private el (s: string) : JsonElement = JsonSerializer.SerializeToElement s

let private evalIn (s: McpHost.Server) (code: string) : string =
    let d = System.Collections.Generic.Dictionary<string, JsonElement>()
    d["code"] <- el code
    match (s.Call("evaluate", d :> System.Collections.Generic.IDictionary<_, _>)).Result with
    | Some r -> r
    | None -> "<нет результата>"

[<Fact>]
let ``STEPS.LIMIT.2: бесконечный цикл Lisp прерывается по шагам, без бюджета и при запасе — прежнее поведение`` () =
    let s = McpHost.Server()
    evalIn s "(define (spin n) (spin (+ n 1)))" |> ignore
    Assert.Equal("(timeout)", evalIn s "(call-with-step-limit 300000 (lambda () (spin 0)))")
    Assert.Equal("(ok 3)", evalIn s "(call-with-step-limit 100000000 (lambda () (+ 1 2)))")
    Assert.Equal("(ok 5)", evalIn s "(call-with-step-limit #f (lambda () 5))")
    Assert.Equal("(timeout)", evalIn s "(call-with-limits #f 300000 (lambda () (spin 0)))")
    Assert.Equal("(timeout)", evalIn s "(call-with-limits 0.3 #f (lambda () (spin 0)))")
    Assert.False(Cancel.requested)
    Assert.Equal(System.Int64.MaxValue, Cancel.stepLimit)
    Assert.Equal("3", evalIn s "(+ 1 2)")

[<Fact>]
let ``STEPS.LIMIT.2: вложенность — внутренний бюджет не продлевает внешний`` () =
    let s = McpHost.Server()
    evalIn s "(define (spin n) (spin (+ n 1)))" |> ignore
    // внутренний 10^12 шагов не продлевает внешний 200 тыс.: внешний возвращает (timeout), внутренний не вернул ничего
    Assert.Equal("(timeout)", evalIn s "(call-with-step-limit 200000 (lambda () (call-with-step-limit 1000000000000 (lambda () (spin 0)))))")
    // внутренний короткий: (timeout) внутри, внешний продолжает и возвращает (ok (timeout))
    Assert.Equal("(ok (timeout))", evalIn s "(call-with-step-limit 100000000 (lambda () (call-with-step-limit 100000 (lambda () (spin 0)))))")
    // часы снаружи, шаги внутри
    Assert.Equal("(timeout)", evalIn s "(call-with-time-limit 0.3 (lambda () (call-with-step-limit 1000000000000 (lambda () (spin 0)))))")
    Assert.Equal(System.Int64.MaxValue, Cancel.stepLimit)
    Assert.False(Cancel.requested)

[<Fact>]
let ``STEPS.LIMIT.2: долгая алгебра F# (перебор подмножеств Цассенхауза) прерывается по шагам`` () =
    // S4 = минимальный многочлен √2+√3+√5+√7: неприводим над Z, но по модулю любого простого раскладывается на малые
    // множители — перебор комбинаций долог; шагов Lisp здесь нет, расход идёт от Cancel.checkWork
    let cs = [| 46225; 0; -5596840; 0; 13950764; 0; -7453176; 0; 1513334; 0; -141912; 0; 6476; 0; -136; 0; 1 |]
    let f = cs |> Array.map BigInteger
    // без бюджета — один множитель (неприводим)
    Assert.Equal(1, (UniFactor.factorSquarefree f).Length)
    let tok = Cancel.pushStepLimit 1L
    try
        Assert.Throws<Cancel.CancelledException>(fun () -> UniFactor.factorSquarefree f |> ignore) |> ignore
    finally
        Cancel.popStepLimit tok
        Cancel.clear ()
    Assert.Equal(System.Int64.MaxValue, Cancel.stepLimit)
    // после снятия бюджета — снова обычный результат
    Assert.Equal(1, (UniFactor.factorSquarefree f).Length)

[<Fact>]
let ``STEPS.LIMIT.3: долгая алгебра F# (умножение многочленов) прерывается бюджетом работы, шаговый бюджет её не считает`` () =
    let s = McpHost.Server()
    // (1+x+…+x^299)^2 — одно обращение к expand: ≈ 90 тыс. умножений коэффициентов, шагов Lisp почти нет
    evalIn s "(define big (cons '+ (map (lambda (k) (list '^ 'x k)) (range 300))))" |> ignore
    // шаговый бюджет (как у Rubi) алгебру не считает — 300 тыс. шагов хватает
    Assert.StartsWith("(ok", evalIn s "(call-with-step-limit 300000 (lambda () (expand (list '* big big)) 1))")
    // бюджет работы — считает: 100 тыс. работы мало (≈ 90 тыс. умножений × вес)
    Assert.Equal("(timeout)", evalIn s "(call-with-work-limit #f 100000 (lambda () (expand (list '* big big)) 1))")
    Assert.Equal("(ok 1)", evalIn s "(call-with-work-limit #f 100000000 (lambda () (expand (list '* big big)) 1))")
    // work-count растёт на алгебре
    Assert.Equal("#t", evalIn s "(let ((w0 (work-count))) (expand (list '* big big)) (> (- (work-count) w0) 300000))")
    Assert.Equal(System.Int64.MaxValue, Cancel.workLimit)
    Assert.False(Cancel.requested)
