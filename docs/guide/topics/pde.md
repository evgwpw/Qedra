# Topic: pde

Examples are Lisp forms in `lisp` blocks, run top to bottom in one fresh session; a line `;=>` after a form is the printed result it must give. Partial differential equations (steps PDE.0-6). The unknown is `(u x t)`; derivatives are nested `(diff (diff (u x t) x) x)`; `u_t`, `u_xx` mean derivatives of the declared unknown inside `pdsolve`, `pde-classify`, `pdsolve-check`, `pde-canonical` only. `pdsolve` tries, in order: characteristics (quasilinear first order, Burgers), d'Alembert (wave on a line or half-line), Laplace/Fourier transforms (infinite domains), separation of variables (segment, rectangle); otherwise it classifies and answers `unknown` with `:hint`. Every answer carries a certificate in `:check`. The other main use is **checking a ready answer** with `pdsolve-check`. In the `math` tool: `pdsolve(u_t + c*u_x = 0, u(x,t), u(x,0) = f(x))`, `pde_canonical(u_xx - u_yy, u(x,y))`, `pde_check(...)`, `sturm_liouville(...)`. Green's functions: `pde-green`; boundary data: `pde-bvp`.

## Functions

* `(pdsolve eq (u x t) cond ... [:domain ((x 0 L) (t 0 inf))] [:terms N])`: dispatcher. Result `(pde-solution :type closed|characteristic|implicit|piecewise|series :status ok|unknown|inconsistent :method characteristics|dalembert|transform|separation :check .. :conditions .. :hint .. :comment ..)`. Never "no solution".
* `(pde-characteristics eq (u x y) [cond])`: `a u_x + b u_y = c` with `a, b, c` depending on `x, y, u`: first integrals of `dx/a = dy/b = du/c`; no data gives `u = x F(y/x)`, Cauchy data `(= (u x 0) (f x))` gives `f(x - ct)`, implicit `u = f(x - u t)` for Burgers with the condition `t < t*` (`t* = -1/min f'`) in `:conditions`.
* `(pde-canonical eq (u x y))`: constant coefficients: `:type`, `:xi`, `:eta`, `:equation` for `w(xi, eta)`; `u_xx - u_yy` gives `xi = x + y`, `eta = x - y`, `w_xi_eta = 0`.
* `(pde-dalembert eq (u x t) cond ...)`: `u_tt = c^2 u_xx + f`, `u(x,0) = phi`, `u_t(x,0) = psi`: line, half-line (`u(0,t) = 0` odd, `u_x(0,t) = 0` even extension, `piecewise` in `x - ct`), Duhamel for `f`.
* `(pde-transform eq (u x t) cond ...)`: without the dispatcher; heat on a half-line (Laplace in `t`: `u(0,t) = g`, `u_x(0,t) = h`, constants: `erfc`, `erf`) and on a line (Fourier: kernel convolution; closed for constant, step, delta, Gauss, cos/sin, else an `integrate` answer, `:type integral`), wave on a half-line with `u(0,t) = g(t)` (`g(t - x/c)`), Poisson in the half-plane `y > 0` (`u(x,0) = f(x)`: atan, Lorentz, integral).
* Disc, ball, cylinder (`:method separation-curvilinear`): `u_rr + u_r/r + u_phiphi/r^2 = 0` or `laplace_beltrami`, `u(R,phi) = f` on `(r 0 R)`/`(r R inf)`: trig polynomial closed, else Poisson integral `partial`; ball: polynomial in `cos theta` or `spherical-y`, far field `(= (at (+ (u r theta) (* E r (cos theta))) (= r inf)) 0)`; disc heat `u(R,t) = 0` and cylinder: `(sum ..)` of `bessel-zero`, `partial`.
* `(pde-classify eq (u x t) cond ...)`: `(pde-class :order .. :linear .. :type elliptic|parabolic|hyperbolic|.. :pattern heat|wave|..)`.
* `(pdsolve-check eq sol (u x t) cond ... [:domain ...])`: certificate: `#t`, `numeric`, `partial` (series), `#f`, `unknown`. Explicit, implicit (`u = f(x - u t)`), `piecewise` and `(sum ...)` answers; a wrong sign, coefficient, extension or violated condition gives `#f`.
* `(pde-status r)`, `(pde-solutions r)`, `(pde-term r)`, `(pde-field r key)`: accessors.
* `(sturm-liouville eq (X x) cond ... (x a b))`: eigenvalues, eigenfunctions, norms of `X'' + lambda X = 0`.
* `(sturm-liouville-check eq (X x) phi lam cond ... (x a b))`: `#t`, `numeric`, `#f`, `unknown`.
* `(eigen-root eq k)`, `(bessel-zero nu k)`: k-th positive root as a symbolic head; numbers by `eigen-root-num`, `eval-num`.

Conditions: `(= (u 0 t) 0)`, `(= (u_x 0 t) 0)`, `(= (at (diff (u x t) x) (= x L)) 0)`, `(bounded (u x t) (= x 0))`. Also `pde-separate`, `pde-subst`, `pdsolve-check-detail`.

## Examples

```lisp
(pde-solutions (pdsolve '(= (+ u_t (* c u_x)) 0) '(u x t) '(= (u x 0) (f x))))
;=> ((= (u x t) (f (+ x (* -1 c t)))))

(pdsolve-check '(= (+ u_t (* c u_x)) 0) '(= (u x t) (f (+ x (* c t)))) '(u x t) '(= (u x 0) (f x)))
;=> #f

(pde-field (pdsolve '(= (+ (* x u_x) (* y u_y)) u) '(u x y)) :solutions)
;=> ((= (u x y) (* x (F (* (^ x -1) y)))))

(define b (pdsolve '(= (+ u_t (* u u_x)) 0) '(u x t) '(= (u x 0) (* -1 x))))

(list (pde-status b) (pde-field b :check) (member? '(< t 1) (pde-field b :conditions)))
;=> (ok #t #t)

(pde-field (pde-canonical '(= u_xx u_yy) '(u x y)) :equation)
;=> (= (diff (diff (w xi eta) xi) eta) 0)

(define half (pdsolve '(= u_tt (* (^ c 2) u_xx)) '(u x t) '(= (u x 0) (phi x)) '(= (u_t x 0) (psi x)) '(= (u 0 t) 0) '(x 0 inf)))

(list (pde-field half :type) (pde-field half :check))
;=> (piecewise #t)

(pdsolve-check '(= u_t (* (^ a 2) u_xx)) '(= (u x t) (* (exp (* -1 t)) (sin x))) '(u x t))
;=> #f

(define h (pdsolve '(= u_t (* k u_xx)) '(u x t) '(= (u 0 t) U0) '(= (u x 0) 0) :domain '((x 0 inf) (t 0 inf))))

(list (pde-status h) (pde-field h :method) (pde-field h :check))
;=> (ok transform numeric)
```

## Pitfalls

* `unknown` from `pdsolve` is not "no solution": no method applied (nonlinear, variable coefficients, boundary data depending on time); see `:hint`, `:comment`.
* A Burgers answer is valid only before breaking: read `:conditions` (`t < t*`). Wave answers assume `c > 0` (`pde-positive`); half-line data must match the boundary (`phi(0) = 0` for Dirichlet, `phi'(0) = 0` for Neumann), also listed in `:conditions`.
* Transforms: `k > 0` and boundedness at infinity are assumed (`pde-positive`, `pde-bounded` in `:conditions`); an `integrate` answer is certified `partial` (equation exact, data by quadrature); no certificate, no answer.
* Data functions `f`, `phi`, `psi` are compared by name; `#t` is exact, `numeric` weaker, `#f` proves a mismatch, `partial` is a series (terms exact, data numeric).
