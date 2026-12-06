# Topic: killing

Lie derivative, Killing vector fields and their Lie algebra, first integrals of geodesics. Conventions of `curvature`: coordinates are a list of symbols, the metric is a matrix (or rank-2 tensor), the variance of a tensor is a list of `up`/`down` per index (vector `(up)`, 1-form `(down)`, metric `(down down)`, scalar `()`). Vector fields are lists of components. Check functions return `#t`/`#f`; a counterfeit gets `#f`.

## Functions

* `(lie-derivative X T variance xs)`: `L_X T` for a scalar, vector, 1-form, `(0,2)` or `(1,1)` tensor; `L_X Y = [X, Y]`, Cartan's formula holds for forms.
* `(lie-bracket X Y xs)`: commutator `[X, Y]^a = X^c d_c Y^a - Y^c d_c X^a`.
* `(killing-residual g xs xi)`, `(killing-equations g xs [xi])`: the tensor `L_xi g` and the equations `L_xi g_ab = 0` (without `xi`: for unknown functions `xi1(x), xi2(x), ...`).
* `(killing-check g xs xi)`: `#t` only if `L_xi g = 0` identically (exact).
* `(killing-summary g xs [atoms [deg]])`: `((vectors ...) (found . k) (bound . N) (complete . #t/#f))`. Vectors come from an ansatz (products of one function per coordinate with unknown coefficients) and every vector is checked exactly. `bound` is an upper bound for the dimension (rank of `L_xi R = 0`, `L_xi dS = 0` at two points). `complete` is `#t` only if `k = N`.
* `(killing-vectors g xs [atoms [deg]])`, `(killing-bound g xs)`: the vectors found and the bound.
* `(killing-algebra g xs vectors)`: structure constants `((i j) ((k . c) ...))` for `i < j` with `[xi_i, xi_j] = sum c xi_k` (indices from 0); `#f` if not Killing or not closed.
* `(killing-algebra-check g xs vectors consts)`, `(killing-jacobi? consts m)`: certificate of the table (sign errors, omissions, extra terms give `#f`) and the Jacobi identity.
* `(geodesic-integrals g xs vectors tau)`: `I = g_ab xi^a dx^b/dtau` for each field; `x^a` are functions `(x tau)`.
* `(geodesic-integral-check g xs tau I)`: `#t` only if `dI/dtau = 0` along the geodesic equations.

## Examples

```lisp
(lie-bracket '(0 x) '(1 0) '(x y))
;=> (0 -1)
```

```lisp
(killing-check '((1 0) (0 (^ (sin th) 2))) '(th ph) '(0 1))
;=> #t
```

```lisp
(killing-check '((1 0) (0 (^ (sin th) 2))) '(th ph) '((sin ph) (* -1 (cot th) (sin ph))))
;=> #f
```

```lisp
(killing-summary '((1 0) (0 1)) '(x y))
;=> ((vectors (1 0) (0 1) ((* -1 y) x)) (found . 3) (bound . 3) (complete . #t))
```

```lisp
(killing-algebra '((1 0) (0 1)) '(x y) '((1 0) (0 1) ((* -1 y) x)))
;=> (((0 2) ((1 . 1))) ((1 2) ((0 . -1))))
```

```lisp
(geodesic-integral-check '((1 0) (0 (^ (sin th) 2))) '(th ph) 's '(* (^ (sin (th s)) 2) (diff (ph s) s)))
;=> #t
```

## Pitfalls

* `found < bound` means the ansatz class is too small, not that there are no more vectors: pass `atoms` (for the upper half plane, `'((1 x (^ x 2)) (1 y (^ y 2)))` with `deg` 2 finds the third field).
* The bound is a numeric rank in two sample points (tolerance `1e-7`), the vectors are exact.
* Unknown functions of the metric (such as `a(t)`) are replaced by test polynomials while sampling; a vector is kept only if it passes the exact check with the real metric.
* Only `1`, `x`, `sin`, `cos`, `cot`, `1/sin`, `1/x` style atoms are tried by default; exponentials and other functions need `atoms`.
