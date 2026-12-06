# Topic: tensors

Abstract tensor expressions (index notation) and a bridge to components. Examples are Lisp forms in `lisp` blocks, run top to bottom in one fresh session; a line `;=> text` after a form is the printed result it must give. An index is `(up a)` or `(down a)`; a tensor term is `(T idx ...)` with a declared name; expressions are `+`, `-`, `*` over terms (numbers and scalars are coefficients). Always quote the expression: Lisp arithmetic would sort and simplify it. Built-in names: `g` (metric), `delta` (Kronecker, one up one down index), `R` (Riemann `R^a_{bcd}`), `Ric`, `G` (Einstein), `Rs` (scalar, rank 0, written `(Rs)`).

## Functions

* `(tensor-declare name rank spec ...)`: declare a tensor; a spec is `(symmetric i j ...)`, `(antisymmetric i j ...)` or `(pair-symmetric (i j) (k l))`, slots counted from 1; `riemann-symmetry` is the ready list for a Riemann-like tensor; `(tensor-declare-eps name n)`: totally antisymmetric epsilon of dimension `n`.
* `(tensor-check-expr e)`: `#t` or an error with a clear message (free indices of the summands differ, an index occurs twice with the same variance or three times, undeclared tensor, wrong rank); `(tensor-valid? e)`: `#t`/`#f`.
* `(tensor-free-indices e)`: free indices with variance in order of appearance; `(tensor-dummies e)`: names of dummy (up + down) indices.
* `(tensor-rename-dummies e)`: dummies renamed `d1, d2, ...` in order of appearance, separately in each summand.
* `(tensor-raise term k)`, `(tensor-lower term k)`: move the index of slot `k` by contracting with `g`.
* `(tensor-simplify e [dim])`: `g^a_b` to `delta`, `g_ab g^bc = delta_a^c`, `delta^a_b T^b` to `T^a`, the trace of `delta` to `dim` if given.
* `(tensor-symmetry-group name)`: slot group as a `group` object on rank + 2 points; the last two points are a sign pair swapped by a generator with sign minus.
* `(tensor-slot-sign name perm)`: `1`, `-1`, `zero` (the tensor vanishes) or `#f` for a permutation of slots `perm` (images from 1), meaning `T(x1..xn) = s T(x_perm(1)..x_perm(n))`; `(tensor-slot-equal? t1 t2)`: the same for two terms without dummies.
* `(tensor-canon m)`: canonical form of a monomial (Butler-Portugal, double coset): factors by head name, each index at the smallest representative under the slot symmetries, swaps of equal factors and, for dummy pairs, renaming and an up/down swap (the metric is built in); the sign goes to the coefficient, `0` if the monomial equals minus itself. `(tensor-canon-sum e)`: canon of every summand (brackets expanded) and collection of like terms. Free indices keep their names and order (by name, then `up` before `down`); dummies become `d1, d2, ...` in order of appearance, the first one down. Self-contractions: `R^a_{bac} = Ric_{bc}`, `Ric^a_a = Rs`, `g`/`delta` contractions are removed.
* `(tensor-components e g coords)`: components of `e` for the metric matrix `g` (curvature convention of `curvature`): a tensor over the free indices or a scalar; dummies are summed.
* `(weyl g xs)`, `(weyl-square g xs)`, `(weyl-check g xs c)`: Weyl tensor `C_abcd` (n >= 3; zero for n = 3 and for conformally flat metrics), `C_abcd C^abcd`, and `#t` only for a traceless tensor equal to `weyl`.
* Orthonormal frames (module `cartan`, same sign conventions as `riemann`): `(make-coframe g xs rows)` (rows: 1-forms or the matrix `E^a_mu`) or `(coframe-diagonal g xs [signs])`; `(cartan-connection cf)` gives `omega^a_b` from `de^a + omega^a_b ^ e^b = 0`, `(cartan-curvature cf)` gives `Omega^a_b = d omega + omega ^ omega = 1/2 R^a_bcd e^c ^ e^d`; `(riemann-frame cf)`, `(riemann-from-cartan cf)` (coordinates, equals `riemann`); `(cartan-check cf)` and `cartan-structure-check`, `cartan-curvature-check`, `cartan-bianchi-check` (`#t`/`#f`, they reject forged `omega`, `Omega`).
* Newman-Penrose (module `np`; signature (-,+,+,+), l.n = -1, m.mbar = 1): `(make-np-tetrad g xs l n m)`, `(np-tetrad-from-coframe cf)`; `np-spin-coefficients`, `np-weyl-scalars` (Psi0..4; Schwarzschild Psi2 = -m/r^3), `np-ricci-scalars`, `np-lambda`, `np-invariants`, `np-petrov` (I II III D N O); `np-check`, `np-psi-check`, `np-spin-check` (`#t`/`#f`).

## Examples

```lisp
(tensor-free-indices '(* 2 (R (up a) (down b) (down a) (down d))))
;=> ((down b) (down d))

(tensor-simplify '(* (g (down a) (down b)) (g (up b) (up c))))
;=> (delta (up c) (down a))

(tensor-slot-sign 'R '(2 1 3 4))
;=> -1

(tensor-canon '(R (down b) (down a) (down c) (down d)))
;=> (* -1 (R (down a) (down b) (down c) (down d)))

(tensor-canon-sum '(- (R (down a) (down b) (down c) (down d)) (R (down c) (down d) (down a) (down b))))
;=> 0

(tensor-canon '(* (R (down a) (down b) (down c) (down d)) (R (up c) (up d) (up a) (up b))))
;=> (* (R (down d1) (down d2) (down d3) (down d4)) (R (up d1) (up d2) (up d3) (up d4)))

(tensor-canon '(R (up a) (down b) (down a) (down c)))
;=> (Ric (down b) (down c))

(tensor-components '(Rs) '((1 0) (0 (^ (sin th) 2))) '(th ph))
;=> 2

(define cf (coframe-diagonal '((1 0) (0 (^ (sin th) 2))) '(th ph)))
;=> cf

(map form->expr (coframe-forms cf))
;=> (dth (* (sin th) dph))

(map (lambda (r) (map form->expr r)) (cartan-curvature cf))
;=> ((0 (* (sin th) (wedge dth dph))) ((* -1 (sin th) (wedge dth dph)) 0))

(cartan-check cf)
;=> #t
```

## Pitfalls

* Slots are numbered from 1; indices of `tensor-components` results are 0-based like `tref`. The Riemann tensor is stored as `R^a_{bcd}` (`R_{abcd} = g_{ae} R^e_{bcd}`), sphere has `Rs > 0`.
* Only permutation symmetries are encoded: the cyclic Bianchi identity of `R` and ε-g relations are not (`tensor-canon` ignores them, so `R_{abcd}R^{acbd}` stays independent of `R_{abcd}R^{abcd}`).
* Nested sums inside a product are accepted by the checker and by `tensor-components`, but `tensor-rename-dummies` asks to expand them first.
* The input language does not expose these names yet.
