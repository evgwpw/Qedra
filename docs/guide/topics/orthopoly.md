# Topic: orthopoly

Examples are Lisp forms in `lisp` blocks, run top to bottom in one fresh session; a line `;=>` after a form is the printed result it must give. Orthogonal polynomials, spherical harmonics and confluent hypergeometric functions (steps LL.2a, LL.2b), DLMF conventions. Integer indices up to 60 give explicit expressions, otherwise the head stays; `eval-num` gives numbers, `diff` works (rules made by `defderiv`). In the `math` tool: `hermite_h(n, x)`, `laguerre_l(n, x)`, `laguerre_l(n, alpha, x)`, `legendre_p(l, m, x)`, `spherical_y(l, m, theta, phi)`, `kummer_m(a, b, z)`, `kummer_u(a, b, z)`, `whittaker_m(k, mu, z)`, `whittaker_w(k, mu, z)`.

## Functions

* `(hermite-h n x)`: physicists' H_n (DLMF 18.3), weight `e^(-x^2)`, `H_n' = 2n H_(n-1)`.
* `(laguerre-l n a x)`, `(laguerre-l n x)`: generalized L_n^(a), weight `x^a e^(-x)`; `a = 0` by default; `(L_n^a)' = -L_(n-1)^(a+1)`.
* `(legendre-p l m x)`: Ferrers P_l^m on `[-1, 1]` with the Condon-Shortley phase (DLMF 14.7.10); negative `m` by 14.9.3; `|m| > l` gives 0; the two-argument form is the Legendre polynomial.
* `(spherical-y l m theta phi)`: Y_l^m normalized on the sphere (14.30.1), `Y_l^(-m) = (-1)^m conj Y_l^m`.
* `(orth-equation-check kind y vars params ...)`: the defining equation (Hermite, Laguerre, associated Legendre, `-Δ_(S^2) Y = l(l+1) Y`): `#t` exact, `numeric`, `#f`.
* `(orth-integral ...)`, `(orth-norm-check ...)`, `(orth-orthogonal-check ...)`: weighted integrals, exact through moments; norms and orthogonality as certificates.
* `(orth-recurrence-check ...)`: three-term recurrence and agreement with independent formulas (explicit sum DLMF 18.5, Rodrigues 14.7.13).
* `(kummer-m a b z)`: M(a, b, z) = 1F1(a; b; z), not normalized (DLMF 13.2.2). `a = -n` gives a polynomial, `a = b` gives `e^z`, `b = 2a` Bessel I; `M' = (a/b) M(a+1, b+1)`.
* `(kummer-u a b z)`: Tricomi U (13.2.6): polynomial for `a = -n`, `z^(-a)` for `b = a+1`, Bessel K for `b = 2a`; numbers by the integral 13.4.4 (also integer `b`), series or asymptotics; `U' = -a U(a+1, b+1)`.
* `(whittaker-m k mu z)`, `(whittaker-w k mu z)`: through M and U (13.14.2-3), `z > 0`.
* `(kummer-equation-check kind y vars params ...)`: `kind` is `kummer` (a b) for `z w'' + (b - z) w' - a w = 0` or `whittaker` (k mu).
* The incomplete gamma Γ(a, z) is the two-argument head `(gamma a z)`.

## Examples

```lisp
(hermite-h 3 'x)
;=> (+ (* -12 x) (* 8 (^ x 3)))

(legendre-p 1 1 'x)
;=> (* -1 (^ (+ 1 (* -1 (^ x 2))) 1/2))

(kummer-m -2 3 'z)
;=> (+ 1 (* -2/3 z) (* 1/12 (^ z 2)))
```
