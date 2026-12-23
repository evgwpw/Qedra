# Topic: integration

Examples are Lisp forms in `lisp` blocks, run top to bottom in one fresh session; a line `;=> text` after a form is the printed result it must give. Data is quoted: `'(* x (exp x))`; infinity is `inf` / `-inf` in Lisp (`∞` only in math syntax).

## Functions

* `(integrate e x)`, `(integrate e x a b)`: indefinite integral of `e` by `x`, or definite (bounds may be `inf`, `-inf`). Unevaluated result `(integrate ...)` means: not found (or not elementary).
* `(int-check F e x)`: `#t` if d/dx `F` = `e` (exact via simplify/together, else numeric at sample points), `#f` otherwise.
* `(int-check-how F e x)`: how it was proved: `simplify`, `together` (exact), `numeric` (sample points), `bad` (wrong).
* `(int-check-rubi F e x)`, `(int-check-rubi-how F e x)`: the same for the Rubi engine, cheapest check first, so rejected candidates stay cheap; `integrate` keeps `int-check`.
* `(risch-integrate e x)`: the Risch algorithm only (exp/log/atan towers, algebraic curves of genus 0 and some more): antiderivative, `F + (integrate R x)` with a proved non-elementary rest, or `#f` = "does not know".
* `(risch-nonelementary? e x)`: `#t` only when it is PROVED that no elementary antiderivative exists; `#f` means "not proved", not "elementary".
* `(risch-special e x)`: the antiderivative through a special function (`erf`, `erfi`, `Ei`, `li`, `Si`) for the common non-elementary cases, else `#f`.
* `(int-has-integrate? e)`: `#t` if an answer still contains an unevaluated `(integrate ...)` (a partial answer).
* `(simplify e)`, `(diff x e)`: to rewrite or differentiate answers; in Lisp the VARIABLE comes first in `diff` (the data form of a derivative inside an equation is `(diff (y x) x)`).

## Examples

```lisp
(integrate '(* x (exp x)) 'x)
;=> (+ (* x (exp x)) (* -1 (exp x)))

(integrate '(^ x 2) 'x 0 1)
;=> 1/3

(integrate '(/ 1 (+ (^ x 2) 1)) 'x '-inf 'inf)
;=> pi

(int-check '(* (+ -1 x) (exp x)) '(* x (exp x)) 'x)
;=> #t

(int-check-how '(* x x) '(* x x) 'x)
;=> bad

(risch-nonelementary? '(exp (^ x 2)) 'x)
;=> #t

(integrate '(/ (exp x) (sqrt (+ 1 (exp (* 2 x))))) 'x)
;=> (log (+ (^ (+ 1 (exp (* 2 x))) 1/2) (exp x)))

(risch-special '(exp (* -1 (^ x 2))) 'x)
;=> (* 1/2 (^ pi 1/2) (erf x))
```

## Outcomes (MCP status)

* `answer`: an antiderivative that passed `int-check` plus a numeric check of the answer itself; sometimes with a condition (`x > 0`: log branch). PARTIAL answer `x*log(log(x)) - integrate(1/log(x), x)` is `answer` too, with a warning; the rest is proved non-elementary (`risch-nonelementary(...)` in `conditions`).
* `nonelementary`: PROVED (Risch/Liouville, or a Hermite remainder for `S(x)*sqrt(q(x))`); certificate `skipped`: no independent check exists. `unknown` / unevaluated `(integrate ...)` without that proof only means "not found" (also after the time budget, 20 s): never say "no antiderivative".
* If the answer is in special functions (Rubi/ansatz after a proof), the status is `answer`: it is not a contradiction.

## Pitfalls

* Order: table, Risch precheck, strategies (rational, trig, algebraic, parts, Risch), a 1 s Rubi pass, then fallbacks (Rubi 6 s, Blake, substitution, ansatz, ...). Every answer is checked by differentiation; the form may differ from a textbook: use `int-check`, not text comparison. Defined up to a constant.
* For common cases the tool `note` names the special function (`exp(-x^2)` erf, `exp(x^2)` erfi, `exp(x)/x` Ei, `1/log x` li, `sin x/x` Si); in the math tool `risch_special(f, x)` returns it. `integrate` may return `erf`/`Ei`/`li`/`hypergeometric-2f1`/`elliptic-f` only via Rubi/ansatz. `diff` knows `erf` but not `Ei`, `li`: do not rely on `int-check` for those.
* Steps: `steps: "full"` shows the technique (`int-by-parts`, `int-substitution`, `int-partial-fractions`, `risch`, ...).
* Radical over an exp/log tower (`x*sqrt(e^x+1)`, `log(x)/sqrt(1+log x)`): a genus-0 curve is rationalized and Risch runs in the parameter: answer or proved `nonelementary`; genus >= 1 with a surviving `x` (`x*e^x*sqrt(e^(3x)+1)`) stays `unknown`. Mixed case: `t = exp(a x)`, `log(a x + b)` or `x^(1/n)`; `x*sqrt(exp(x)+1)` stays "not found", not "non-elementary". Nested radical `sqrt(1+sqrt(x+1))`: substitution.
* A float (`0.5`) makes the answer inexact; use `1/2`. Hidden zero coefficients are removed before Risch; a constant not provably zero (`const-zero?` gives `unknown`) makes Risch answer "not known", never a guessed proof.
* Definite integrals with a singularity inside `(a, b)` are not substituted blindly: `(integrate '(^ x -2) 'x -1 1)` stays unevaluated (divergent: condition `(divergent form "reason")`). Improper results: certificate kind `definite`.
* Symbols are arbitrary complex numbers unless declared; parameters (`1/(x^2+a)`, `x^a`): unless `declare` decides the sign/zero, the answer is `(piecewise ((cond ans) ...))`, checked by `(int-piecewise-check pw e x)`; plain data, `diff` ignores it.

## Also (exported helpers)

Elliptic integrals (arguments `phi`, modulus `k`): `elliptic-f`, `elliptic-e`, `elliptic-pi`, `elliptic-k`, `elliptic-ec`; `int-elliptic` reduces elliptic integrands. Chebyshev binomial integrals `x^m (a + b x^n)^p`: `int-chebyshev`, `int-cheb-form`, `int-cheb-elementary?`. Extension points: `int-rule`, `int-add-strategy`, `int-guard`; `int-num` evaluates a limit value to a number or `#f`. Algebraic-curve internals are listed in `not-covered.txt`.
