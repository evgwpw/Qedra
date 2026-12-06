# Topic: angular momentum

Clebsch-Gordan coefficients, Wigner 3j, 6j, 9j symbols and Wigner D functions for any integer and half-integer `j`. Moments and projections are rational numbers (`1/2`, `3/2`, `2`); floats and non-half-integers are an error. Answers are exact: a rational number or `c*sqrt(s)` with square-free `s`. Outside the selection rules (triangle with integer sum, `M = m1 + m2`, `|m| <= j`, `j - m` integer) the value is `0`. Phase: Condon-Shortley, `<j1 j1; j2 (J-j1) | J J> > 0`. Every check function takes a claimed answer and returns `#t`/`#f` by independent identities; a counterfeit gets `#f`.

## Functions

* `(clebsch-gordan j1 m1 j2 m2 J M)`: `<j1 m1; j2 m2 | J M>`.
* `(clebsch-gordan-table j1 j2)`: all non-zero entries `(m1 m2 J M value)`.
* `(clebsch-gordan-table-check j1 j2 table)`: orthogonality and the lowering-operator relation (exact), Condon-Shortley sign, selection rules.
* `(wigner-3j j1 j2 j3 m1 m2 m3)`: 3j symbol, `(-1)^(j1-j2-m3)/sqrt(2 j3+1) * <j1 m1; j2 m2 | j3 -m3>`.
* `(wigner-3j-check j1 j2 j3 m1 m2 m3 v)`: Racah formula, link with CG, column permutations, sign change of all `m`, sum rule.
* `(wigner-6j j1 j2 j3 j4 j5 j6)`: 6j symbol `{j1 j2 j3; j4 j5 j6}` (Racah sum).
* `(wigner-6j-check j1 ... j6 v)`: Racah formula, sum of four 3j, symmetries, orthogonality.
* `(wigner-9j a b c d e f g h i)`: 9j symbol as a sum of three 6j (`wigner-9j-check` checks a claimed value by symmetries).
* `(wigner-small-d j m' m beta)`: `d^j_{m'm}(beta)`, an expression in `cos(beta/2)`, `sin(beta/2)`, or a number for a float `beta`.
* `(wigner-small-d-matrix j beta)`, `(wigner-small-d-matrix-check j beta M)`: matrix and its certificate (unitarity, symmetries, group law along y, link with `legendre-p`).
* `(wigner-big-d j m' m alpha beta gamma)`: `D = e^(-i m' alpha) d e^(-i m gamma)` (`wigner-big-d-matrix` gives the matrix).
* `(wigner-euler-compose R1 R2)`, `(wigner-big-d-group-check j R1 R2 [R3])`: `D(R1) D(R2) = D(R3)`, angles are `(alpha beta gamma)` floats.

## Examples

```lisp
(clebsch-gordan 1 0 1 0 2 0)
;=> (* 1/3 (^ 6 1/2))
```

```lisp
(wigner-3j 1 1 2 0 0 0)
;=> (* 1/15 (^ 30 1/2))
```

```lisp
(wigner-6j 2 2 2 2 2 2)
;=> -3/70
```

```lisp
(wigner-small-d 1/2 1/2 -1/2 'b)
;=> (* -1 (sin (* 1/2 b)))
```

```lisp
(clebsch-gordan-table-check 1 1/2 (clebsch-gordan-table 1 1/2))
;=> #t
```

```lisp
(wigner-3j-check 1 1 3 0 0 0 1/2)
;=> #f
```

## Pitfalls

* Pass `j` and `m` as exact numbers: `1/2`, not `0.5`.
* The 3j value picks up `(-1)^(j1+j2+j3)` under an odd permutation of columns and under `m -> -m`; 6j symbols are invariant under column permutations.
* `wigner-small-d` with a symbolic `beta` gives half angles; use a float `beta` for numbers.
* Angles of `wigner-big-d-group-check` must be floats; half-integer `j` needs the exact SU(2) angles from `wigner-euler-compose`.
