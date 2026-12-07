# Topic: pde-green

Examples are Lisp forms in `lisp` blocks, run top to bottom in one fresh session; a line `;=>` after a form is the printed result it must give. Green's functions (step PDE.5). **Convention:** `G` solves `L G = delta` with `L` chosen so the kernel is positive (causal): `-Delta` (Laplace), `-Delta - k^2` (Helmholtz), `d_t - k Delta` (heat), `d_tt - c^2 d_xx` (wave), `L u = -(p u')' + q u` (Sturm-Liouville). Then `L u = f` is solved by `u = integral of G f`, and `Delta u = -q delta` gives `u = q G`. Every result is an object `(green :kind .. :kernel .. :status ok|unknown .. :check #t|numeric|#f|unknown .. :comment ..)`; no certificate, no answer. `pdsolve` uses the same code: a boundary value problem in one variable `(u x)`, point sources of Poisson in the plane and space, heat on a half-line with zero boundary value (`:method green`).

In the `math` tool the names are `green_fundamental("laplace", 3)`, `green_sl(1, 0, [x, 0, 1], dirichlet, dirichlet)`, `green_reflection("heat", "half-line", dirichlet)`, `green_series("interval", 1, dirichlet, dirichlet)`, `green_kernel(g)`, `green_field(g, "left")` (kinds and domains are strings, vectors stand for lists).

## Functions

* `(green-fundamental kind n [param])`: catalog, `kind` `laplace` (n = 2: `-log r/(2 pi)`, n >= 3), `helmholtz` (n = 2, 3; param `k`), `heat` (n >= 1; `k`), `wave` (n = 1; `c`); kernel in `r` (and `t`).
* `(green-fundamental-check kind n kernel [param])`: `L G = 0` for `r != 0` and unit flux through a small sphere (heat: `integral G = 1`); `1/(2 pi r)` instead of `1/(4 pi r)`, a wrong sign, an unnormalized kernel give `#f`.
* `(green-reflection kind domain bc [param])`: `half-line` (`heat`, `wave`; `dirichlet` odd, `neumann` even extension; variables `x xi t`), `half-plane` (`laplace`, `x y xi eta`, field `:poisson-kernel`), `ball` (`laplace`, `dirichlet`, radius `R`, Kelvin inversion; `r rho gamma`).
* `(green-reflection-check kind domain bc kernel [param])`: equation, boundary value, normalization, regularity of `G - G0` at the source; a wrong image point or sign gives `#f`.
* `(green-sl p q (x a b) left right [:solutions (y1 y2)])`: segment, `left`/`right` are `dirichlet`, `neumann`, `(robin al be)` (`al u + be u' = 0`); `G = -u1(x<) u2(x>)/(p W)`, kernel `(piecewise ...)`, fields `:left :right :wronskian`; resonance (`p W = 0`) gives `unknown` with the reason.
* `(green-sl-check kernel p q (x a b) left right)`: equation on both sides, end conditions, continuity, jump `G'(xi+) - G'(xi-) = -1/p`; a dropped Wronskian or wrong `p` gives `#f`.
* `(green-solve-sl p q f (x a b) left right [:values (ga gb)])`: `pde-solution` `(= (u x) ..)`, closed if `integrate` succeeds, else `:type integral` checked numerically.
* `(green-series 'interval L left right)`, `(green-series 'rectangle a b)`: bilinear series `sum phi_n(x) phi_n(xi)/lambda_n` from `sturm-liouville`, compared with the closed form at 5 points (`numeric`).
* `(green-series-check kernel 'interval L left right)`: series against the closed form, `numeric`, `#f`, `unknown`.
* `(green-field g key)`, `(green-kernel g)`, `(green-status g)`, `(green-certificate g)`: accessors.

## Examples

```lisp
(define g (green-fundamental 'laplace 3))

(list (green-status g) (green-certificate g) (green-kernel g))
;=> (ok #t (* 1/4 (^ pi -1) (^ r -1)))

(green-fundamental-check 'laplace 3 '(/ 1 (* 2 pi r)))
;=> #f

(green-field (green-sl 1 0 '(x 0 1) 'dirichlet 'dirichlet) :left)
;=> (* x (+ 1 (* -1 xi)))

(green-status (green-sl 1 0 '(x 0 1) 'neumann 'neumann))
;=> unknown

(pde-solutions (pdsolve '(= (* -1 (diff (diff (u x) x) x)) 1) '(u x) '(= (u 0) 0) '(= (u 1) 0) '(x 0 1)))
;=> ((= (u x) (+ (* 1/2 x) (* -1/2 (^ x 2)))))

(green-field (green-reflection 'laplace 'half-plane 'dirichlet) :poisson-kernel)
;=> (/ y (* pi (+ (^ (- x xi) 2) (^ y 2))))

(green-series-check '(sum (/ (* 2 (sin (* n pi x)) (sin (* n pi xi))) (* 2 (^ n 2) (^ pi 2))) n 1 inf) 'interval 1 'dirichlet 'dirichlet)
;=> #f
```

## Pitfalls

* `unknown` is not "no Green's function": read `:comment` (resonance, unsupported condition, an integral that could not be checked). Neumann-Neumann on a segment has a zero eigenvalue, so there is no ordinary Green's function.
* Parameters (`k`, `c`) are assumed positive, recorded in the conditions; the kernels are valid for `t > 0` (heat, wave).
* Wave answers are only checked numerically (`numeric`); heat normalization is by quadrature.
* A boundary problem is solved only in self-adjoint form `-(p u')' + q u = f`; Robin conditions through `pdsolve` are written as one sum, e.g. `(+ (u_x 1) (* 2 (u 1)))`.
