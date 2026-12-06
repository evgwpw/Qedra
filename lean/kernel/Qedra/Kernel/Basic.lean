/-
Ядро проверки Qedra: выражения и их вещественная семантика (этап 1, LEAN.KERNEL.1).

Модуль без теорем: только данные и вычислимая семантика `eval`, чтобы дальше
производная, нормализация и проверка сертификата были обычными функциями Lean.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Qedra.Kernel.Elliptic
import Qedra.Kernel.Erfi

namespace Qedra.Kernel

/-- Выражение ядра: рациональные константы, переменные по индексу, поле, степени,
корень, экспонента, логарифм и синус с косинусом (шаг LEAN.KERNEL.8: из тригонометрии
только `sin`/`cos` — у них производные замкнуты, `tan` сводится к ним отношением). -/
inductive AExpr where
  | lit (q : ℚ)
  /-- Число `π`: константа ответа и множитель в производной `erfi`. -/
  | pi
  | var (i : ℕ)
  | add (a b : AExpr)
  | sub (a b : AExpr)
  | mul (a b : AExpr)
  | div (a b : AExpr)
  | powNat (a : AExpr) (n : ℕ)
  | sqrt (a : AExpr)
  | exp (a : AExpr)
  | log (a : AExpr)
  | sin (a : AExpr)
  | cos (a : AExpr)
  | atan (a : AExpr)
  | asin (a : AExpr)
  | acos (a : AExpr)
  /-- Неполный эллиптический интеграл первого рода: амплитуда — выражение,
  модуль — рациональная константа (голова `EllipticF`, шаг LEAN.ELLIPTIC.WIRE). -/
  | ellipticF (a : AExpr) (k : ℚ)
  /-- Мнимая функция ошибок `erfi u = (2/√π)·∫₀^u exp(t²) dt` (шаг LEAN.ERFI). -/
  | erfi (a : AExpr)
  /-- Вещественная степень с рациональным показателем: голова `x^(p/q)` (шаг LEAN.RPOW).
  Производная — `Real.hasDerivAt_rpow_const`, область — `0 < a` или `1 ≤ q`. -/
  | rpow (a : AExpr) (q : ℚ)
  deriving DecidableEq, Repr

namespace AExpr

/-- Значение выражения в точке `ρ` (значения переменных).
Семантика невычислима (ℝ-деление в Mathlib), поэтому проверка сертификата идёт
по данным (`Poly`/`Norm`/`check`), а эта функция связывает их с теоремой. -/
noncomputable def eval : AExpr → (ℕ → ℝ) → ℝ
  | .lit q, _ => (q : ℝ)
  | .pi, _ => Real.pi
  | .var i, ρ => ρ i
  | .add a b, ρ => a.eval ρ + b.eval ρ
  | .sub a b, ρ => a.eval ρ - b.eval ρ
  | .mul a b, ρ => a.eval ρ * b.eval ρ
  | .div a b, ρ => a.eval ρ / b.eval ρ
  | .powNat a n, ρ => (a.eval ρ) ^ n
  | .sqrt a, ρ => Real.sqrt (a.eval ρ)
  | .exp a, ρ => Real.exp (a.eval ρ)
  | .log a, ρ => Real.log (a.eval ρ)
  | .sin a, ρ => Real.sin (a.eval ρ)
  | .cos a, ρ => Real.cos (a.eval ρ)
  | .atan a, ρ => Real.arctan (a.eval ρ)
  | .asin a, ρ => Real.arcsin (a.eval ρ)
  | .acos a, ρ => Real.arccos (a.eval ρ)
  | .ellipticF a k, ρ => Qedra.Kernel.ellipticF (a.eval ρ) (k : ℝ)
  | .erfi a, ρ => Qedra.Kernel.erfi (a.eval ρ)
  | .rpow a q, ρ => (a.eval ρ) ^ (q : ℝ)

/-- Подстановка значения переменной с индексом `i` (для производной по ней). -/
def setVar (ρ : ℕ → ℝ) (i : ℕ) (y : ℝ) : ℕ → ℝ :=
  fun j => if j = i then y else ρ j

/-- Номер конструктора: первый уровень структурного сравнения атомов. -/
def tag : AExpr → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .add _ _ => 2
  | .sub _ _ => 3
  | .mul _ _ => 4
  | .div _ _ => 5
  | .powNat _ _ => 6
  | .sqrt _ => 7
  | .exp _ => 8
  | .log _ => 9
  | .sin _ => 10
  | .cos _ => 11
  | .atan _ => 12
  | .asin _ => 13
  | .acos _ => 14
  | .ellipticF _ _ => 15
  | .rpow _ _ => 16
  | .pi => 17
  | .erfi _ => 18

/-- Структурный порядок выражений. Нужен только для канонического вида монома
(чтобы `x*y` и `y*x` давали одинаковую нормальную форму); на значение он не влияет. -/
def lt (a b : AExpr) : Bool :=
  if a.tag < b.tag then true
  else if b.tag < a.tag then false
  else
    match a, b with
    | .lit x, .lit y => decide (x < y)
    | .var i, .var j => i < j
    | .add a1 b1, .add a2 b2 => if lt a1 a2 then true else if lt a2 a1 then false else lt b1 b2
    | .sub a1 b1, .sub a2 b2 => if lt a1 a2 then true else if lt a2 a1 then false else lt b1 b2
    | .mul a1 b1, .mul a2 b2 => if lt a1 a2 then true else if lt a2 a1 then false else lt b1 b2
    | .div a1 b1, .div a2 b2 => if lt a1 a2 then true else if lt a2 a1 then false else lt b1 b2
    | .powNat a1 n1, .powNat a2 n2 =>
        if lt a1 a2 then true else if lt a2 a1 then false else n1 < n2
    | .sqrt a1, .sqrt a2 => lt a1 a2
    | .exp a1, .exp a2 => lt a1 a2
    | .log a1, .log a2 => lt a1 a2
    | .sin a1, .sin a2 => lt a1 a2
    | .cos a1, .cos a2 => lt a1 a2
    | .atan a1, .atan a2 => lt a1 a2
    | .asin a1, .asin a2 => lt a1 a2
    | .acos a1, .acos a2 => lt a1 a2
    | .ellipticF a1 k1, .ellipticF a2 k2 =>
        if lt a1 a2 then true else if lt a2 a1 then false else k1 < k2
    | .rpow a1 q1, .rpow a2 q2 =>
        if lt a1 a2 then true else if lt a2 a1 then false else q1 < q2
    | .erfi a1, .erfi a2 => lt a1 a2
    | _, _ => false
termination_by sizeOf a + sizeOf b

/-! ### Канонизация выражения (шаг LEAN.KERNEL.10)

Атомы в `Poly` сравниваются синтаксически, а `norm` кладёт в атом исходное подвыражение: `D(atan(x²))`
даёт `2x·1` и `1+(x²)²`, ответ CAS — `2x` и `1+x⁴`. `canon` снимает литеральный мусор (складка
констант, `^1`, `*1`, `+0`, `(a^m)^n → a^(mn)`); значение сохраняется — лемма `eval_canon` в `Sound.lean`. -/

/-- Сложение с чисткой: константы складываются, `+0` снимается, слагаемые упорядочиваются
по `AExpr.lt` (иначе `1+x⁴` и `x⁴+1` считались бы разными атомами). -/
def mkAdd (a b : AExpr) : AExpr :=
  match a, b with
  | .lit x, .lit y => .lit (x + y)
  | .lit 0, b => b
  | a, .lit 0 => a
  | a, b => if lt b a then .add b a else .add a b

/-- Вычитание с чисткой: константы вычитаются, `−0` снимается. -/
def mkSub (a b : AExpr) : AExpr :=
  match a, b with
  | .lit x, .lit y => .lit (x - y)
  | a, .lit 0 => a
  | a, b => .sub a b

/-- Деление с чисткой: `/1` снимается (литералы делятся ещё в `mkMul`/`mkPow`). -/
def mkDiv (a b : AExpr) : AExpr :=
  match b with
  | .lit 1 => a
  | b => .div a b

/-- Умножение с чисткой: константы перемножаются, `0` и `1` убираются, множители
упорядочиваются по `AExpr.lt` (чтобы `2·x` и `x·2` внутри атома совпадали). -/
def mkMul (a b : AExpr) : AExpr :=
  match a, b with
  | .lit x, .lit y => .lit (x * y)
  | .lit 0, _ => .lit 0
  | _, .lit 0 => .lit 0
  | .lit 1, b => b
  | a, .lit 1 => a
  -- `a · (1/c) = a/c` — одна форма дроби: иначе `log (x·(1/(2+x)))` и `log (x/(2+x))`
  -- дают разные атомы (шаг LEAN.EXPADD).
  | a, .div (.lit 1) c => mkDiv a c
  | .div (.lit 1) c, b => mkDiv b c
  | a, b => if lt b a then .mul b a else .mul a b

/-- Степень с чисткой: `a^0 = 1`, `a^1 = a`, константа возводится, `(a^m)^n = a^(m·n)`. -/
def mkPow (a : AExpr) (n : ℕ) : AExpr :=
  if n = 0 then .lit 1
  else if n = 1 then a
  else
    match a with
    | .lit x => .lit (x ^ n)
    | .powNat b m => .powNat b (m * n)
    | a => .powNat a n

/-- Каноническая форма выражения: те же операции, но без литерального мусора. -/
def canon : AExpr → AExpr
  | .lit q => .lit q
  | .pi => .pi
  | .var i => .var i
  | .add a b => mkAdd (canon a) (canon b)
  | .sub a b => mkSub (canon a) (canon b)
  | .mul a b => mkMul (canon a) (canon b)
  | .div a b => mkDiv (canon a) (canon b)
  | .powNat a n => mkPow (canon a) n
  | .sqrt a => .sqrt (canon a)
  | .exp a => .exp (canon a)
  | .log a => .log (canon a)
  | .sin a => .sin (canon a)
  | .cos a => .cos (canon a)
  | .atan a => .atan (canon a)
  | .asin a => .asin (canon a)
  | .acos a => .acos (canon a)
  | .ellipticF a k => .ellipticF (canon a) k
  | .erfi a => .erfi (canon a)
  | .rpow a q => if q * 2 = 1 then .sqrt (canon a) else .rpow (canon a) q

end AExpr

end Qedra.Kernel
