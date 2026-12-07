# Topic: pde-similarity

Examples are Lisp forms in `lisp` blocks, run top to bottom in one fresh session; a line `;=>` after a form is the printed result it must give. Similarity solutions and the biharmonic equation (step PDE.7). The scaling group `x -> L^a x, t -> L^b t, u -> L^c u` must leave the equation and the data invariant; the exponents are the kernel of a linear system (rows: equal weights of the terms, agreement with the data). Then `xi = x/t^beta`, `u = t^gamma f(xi)` reduces the PDE to an ODE for `f` (`dsolve`), the constants come from the conditions at `xi = 0` and `xi -> inf` (limits). Every answer is certified by `pdsolve-check`; an ODE without a closed form gives `:status partial` with the ansatz, the ODE and its conditions; no certificate, no answer. `pdsolve` uses it as method `similarity` (after Green) and `polynomial`; nonlinear equations of order >= 2 go to `similarity`.

In the `math` tool: `pde_scaling(u_t = k*u_xx, u(x,t), u(0,t) = 1, u(x,0) = 0)`, `pde_similarity(...)`, `pde_biharmonic_polynomials([x, y], 3)`, `pde_biharmonic_radial(2)`, `pde_airy_stress(x^2*y, [x, y])`, `pde_airy_check(...)`.

## Functions

* `(pde-scaling eq (u x t) cond ...)`: `(scaling :status ok :exponents (a b c) :time .. :space .. :beta .. :gamma .. :variable (= xi ..) :ansatz ..)`, exponents normalized to `b = 1`; or `:status unknown` with the reason (data not homogeneous, a family of groups, e.g. zero data).
* `(pde-similarity eq (u x t) cond ... [:domain ..])`: `pde-solution` `:method similarity`, `:type similarity|closed`, `:status ok|partial|unknown`, `:ode`, `:variable`, `:exponents`, `:ode-conditions` (partial). Delta data `M delta(x)` add the mass condition `integral f = M`; oscillating boundary `u(0,t) = a cos(w t) + b sin(w t)` (heat) goes by the complex amplitude `Re((a - i b) e^{i w t} F(y))`.
* `(pde-biharmonic-polynomials (x y ..) deg)`: basis of polynomials of degree <= `deg` with `Delta^2 p = 0` (14 in the plane for 4, 34 in space); `pdsolve` of `Delta^2 u = 0` without conditions gives the general one up to `:degree` (default 4), `:type polynomial`.
* `(pde-biharmonic-radial n)`: radial solutions in R^n: `r^p`, `p` in `0, 2-n, 2, 4-n`, plus `r^p log r` when exponents coincide (plane: `1, log r, r^2, r^2 log r`).
* `(pde-airy-stress phi (x y))`: `sigma_xx = phi_yy`, `sigma_yy = phi_xx`, `sigma_xy = -phi_xy`; `(pde-airy-check phi (x y))`: `#t` if `Delta^2 phi = 0` (equilibrium holds identically), `#f` otherwise.

## Examples

```lisp
(pde-field (pde-scaling '(= u_t (* k u_xx)) '(u x t) '(= (u x 0) u0) '(= (u 0 t) 0)) :exponents)
;=> (1/2 1 0)

(define s (pde-similarity '(= u_t (* k u_xx)) '(u x t) '(= (u x 0) u0) '(= (u 0 t) 0)))

(list (pde-status s) (pde-field s :check) (pde-solutions s))
;=> (ok numeric ((= (u x t) (* u0 (erf (* 1/2 (^ k -1/2) (^ t -1/2) x))))))

(pde-solutions (pde-similarity '(= u_t (* k u_xx)) '(u x t) '(= (u x 0) (* m (dirac x)))))
;=> ((= (u x t) (* 1/2 (^ k -1/2) m (^ pi -1/2) (^ t -1/2) (exp (* -1/4 (^ k -1) (^ t -1) (^ x 2))))))

(pde-solutions (pdsolve '(= u_t (* nu u_yy)) '(u y t) '(= (u 0 t) (* uu (cos (* w t)))) :domain '((y 0 inf) (t 0 inf))))
;=> ((= (u y t) (* uu (cos (+ (* t w) (* -1 y (^ (* 1/2 (^ nu -1) w) 1/2)))) (exp (* -1 y (^ (* 1/2 (^ nu -1) w) 1/2))))))

(define bl (pdsolve '(= (+ (* psi_y psi_xy) (* -1 psi_x psi_yy)) (* nu psi_yyy)) '(psi x y) '(= (psi x 0) 0) '(= (psi_y x 0) 0) '(= (at (diff (psi x y) y) (= y inf)) uinf)))

(list (pde-status bl) (pde-field bl :ode))
;=> (partial (= (+ (* -1 nu (diff (diff (diff (f xi) xi) xi) xi)) (* -1/2 (diff (diff (f xi) xi) xi) (f xi))) 0))

(pdsolve-check '(= u_t (diff (diff (^ u 2) x) x)) '(= (u x t) (* (^ t -1/3) (- aa (/ (^ x 2) (* 12 (^ t 2/3)))))) '(u x t))
;=> #t

(pde-biharmonic-radial 2)
;=> (1 (log r) (^ r 2) (* (^ r 2) (log r)))

(list (pde-airy-check '(* x x y) '(x y)) (pde-airy-check '(^ x 4) '(x y)))
;=> (#t #f)
```

## Pitfalls

* `unknown` is not "no similarity solution": read `:comment` (data not homogeneous, a family of groups, an unsupported condition, a limit that could not be computed). Zero data give a family of groups, not a solution.
* Parameters (`k`, `nu`, `w`) are assumed positive, recorded in `:conditions`. The role of time is the variable of the pattern (heat, wave), otherwise the one with the lower derivative order (Blasius: `x`).
* `partial` is an honest ODE answer (Blasius, Barenblatt): the reduction is checked by substitution, the ODE itself is not solved in closed form. A profile can be checked against it by hand or with `pdsolve-check`.
* The Barenblatt profile `t^(-1/3)(A - xi^2/12)` is checked inside its support only (the positive part is not a smooth expression).
