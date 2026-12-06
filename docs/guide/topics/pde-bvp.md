# Topic: pde-bvp

Examples are Lisp forms in `lisp` blocks, run top to bottom in one fresh session; a line `;=>` after a form is the printed result it must give. Boundary value problems with data (step PDE.6b.1); same `pdsolve` and certificates `#t` / `numeric` / `partial` / `#f` as topic `pde`. Covered: **Neumann and Robin with data** (`u_x(0,t) = a`, `u_x(L,t) + h u(L,t) = b`, also functions `g(t)`) for heat and wave on a segment; sources (Duhamel); Laplace and Poisson in a rectangle, disc and ball; Neumann in a rectangle, disc, ball; heat in a disc with an insulated boundary. A data-free single mode folds into a closed answer.

## Functions

* `(pdsolve eq (u x t) cond ... [:domain ((x 0 L) (t 0 inf))] [:terms N])`: dispatcher; boundary data go to `separation` (rectangle, segment) or `separation-curvilinear` (disc, ball).
* `(pdsolve-check eq sol (u x t) cond ... [:domain ...])`: certificate of an answer with data: `#t`, `numeric`, `partial`, `#f`, `unknown`.
* `(pde-separate eq (u x t) cond ... [:terms N])`: separation without the dispatcher (segment, rectangle).
* `(pde-curvilinear eq (u r phi) cond ...)`: disc, ball, cylinder without the dispatcher.
* `(pde-field r key)`: `:status` (`ok`, `unknown`, `inconsistent`), `:check`, `:constants`, `:comment`.

## How it works

* **Shift.** Boundary data `g(t)` (or both ends Neumann, where a steady part does not exist) is removed by `v(x,t)` linear (or quadratic) in `x` with `c0 v + c1 v_x = g` at the ends; `w = u - v` has zero data and the source `f + k v_xx - v_t` (wave: `- v_tt`), solved by Duhamel: `T_n' + k lambda_n T_n = q_n(t)`. An unknown `g(t)` gives `unknown` (the Duhamel integral is not evaluated). The total flux of Neumann data feeds the mean: `u_x(0)=1`, `u_x(1)=3` makes the mean grow like `2t`.
* **Neumann on every side or on the boundary of a disc/ball:** solvable only if the total flux is `0` (rectangle: `(m_r - m_l)/Lx + (m_t - m_b)/Ly = 0`, disc: mean of `u_r(R, phi)` is `0`). Provably nonzero gives `:status inconsistent` with the reason; the answer is given **up to the constant `C1`** (`:constants (C1)`, condition `pde-up-to-constant`).
* **Poisson:** rectangle `Delta u = F` with Dirichlet data: `F` expands in `X_n(x)`, `Y_n'' - mu^2 Y_n = F_n(y)` has a polynomial particular part and `sh` terms (stable form with `sh(mu(yb - y))/sh(mu L)`); disc `Delta u = c r^p {1, cos m phi, sin m phi}`, ball `Delta u = c r^p`: a particular polynomial plus a harmonic part with data `g - u_p(R)`.
* **Heat in a disc, `u_r(R,t) = 0`:** `c0 + sum c_n J0(j_n r/R) e^{-k j_n^2 t/R^2}`, `j_n = (bessel-zero 1 n)` (zeros of `J0' = -J1`), `c0` the mean of `u(r,0)`.

## Examples

```lisp
(define d (pdsolve '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) 0) '(u r phi) '(= (u_r R phi) (cos (* 2 phi))) '(r 0 R)))

(list (pde-status d) (pde-field d :check) (pde-field d :constants))
;=> (ok #t (C1))

(pde-status (pdsolve '(= (+ u_rr (/ u_r r) (/ u_phiphi (^ r 2))) 0) '(u r phi) '(= (u_r R phi) (+ 1 (cos phi))) '(r 0 R)))
;=> inconsistent

(define p (pdsolve '(= (+ u_xx u_yy) -1) '(u x y) '(= (u 0 y) 0) '(= (u 1 y) 0) '(= (u x 0) 0) '(= (u x 1) 0) '(x 0 1) '(y 0 1)))

(list (pde-status p) (pde-field p :check))
;=> (ok partial)

(define h (pdsolve '(= u_t u_xx) '(u x t) '(= (u_x 0 t) 1) '(= (u_x 1 t) 3) '(= (u x 0) 0) '(x 0 1) '(t 0 inf)))

(list (pde-status h) (pde-field h :check))
;=> (ok partial)

(pde-status (pdsolve '(= (+ u_xx u_yy) 0) '(u x y) '(= (u_x 0 y) 0) '(= (u_x 1 y) 0) '(= (u_y x 0) 0) '(= (u_y x 1) 1) '(x 0 1) '(y 0 1)))
;=> inconsistent
```

## Pitfalls

* A Neumann answer is **never unique**: `C1` stays free; a check against data accepts any `C1`, an answer without it only fixes one choice.
* Rectangle Poisson supports Dirichlet conditions only; Neumann Poisson, `g(t)` as an unknown function, a non-polynomial disc source, exterior Poisson and nonzero flux on the heated disc boundary answer `unknown` with a reason.
* `partial` for a series: equation and conditions per term exactly or numerically, data by projections and completeness (not a convergence proof).
