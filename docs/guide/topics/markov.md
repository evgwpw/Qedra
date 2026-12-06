# Topic: markov

Finite Markov chains with exact arithmetic (integers, fractions, symbolic parameters). A chain is a transition matrix `P` as a list of rows; rows are distributions (exact non-negative numbers, each row sums to 1), states are `0 … n-1`. A matrix may be wrapped with `(markov-chain P)`, which validates it. Every answer comes with a certificate: the equations `πP = π`, `Σπ = 1`, first-step equations, class connectivity and cycle gcd. Check functions return `#t`/`#f`; a counterfeit answer gets `#f`.

## Functions

* `(markov-chain P)`: validate and wrap the matrix (square, exact numbers, sums of rows = 1; otherwise an error).
* `(markov-chain-check P)`: `#t` if `P` is a valid chain, `#f` otherwise.
* `(markov-classes P)`: communicating classes as `(class states closed period cycle-lengths)`.
* `(markov-classes-check P classes)`: certificate for classes (strong components, closedness, paths, period).
* `(markov-period P states)`: period of a class (gcd of closed-walk lengths through a state).
* `(markov-absorbing-states P)`: absorbing states (closed classes of size one).
* `(markov-stationary P)`: one stationary distribution `π` per closed class (`πP = π`, `Σπ = 1`).
* `(markov-stationary-check P pi)`: substitute `π` into `πP = π` and `Σπ = 1`.
* `(markov-absorption P)`: `(absorption transient closed N B t)` with `N = (I − Q)^-1`, `B = N·R`, `t = N·1`.
* `(markov-absorption-check P result)`: certificate `N·(I − Q) = I`, `B = Q·B + R`, `t = 1 + Q·t`, rows of `B` sum to 1.
* `(markov-power P n)`: `P^n` for an integer `n >= 0`; a symbolic `n` is done by diagonalization, otherwise `(unknown reason)`.
* `(markov-power-check P n result)`: `P^n` equals the direct product (for symbolic `n`: substitution `n = 0, 1, 2, 3`).

## Examples

```lisp
(markov-stationary '((3/4 1/4) (3/4 1/4)))
;=> ((3/4 1/4))
```

```lisp
(markov-classes '((1 0 0) (1/2 0 1/2) (0 0 1)))
;=> ((class (0) #t 1 (1)) (class (1) #f 0 ()) (class (2) #t 1 (1)))
```

```lisp
(markov-absorption '((1 0 0) (1/2 0 1/2) (0 0 1)))
;=> (absorption (1) (0 2) ((1)) ((1/2 1/2)) (1))
```

```lisp
(markov-power '((1/2 1/2) (1/4 3/4)) 2)
;=> ((3/8 5/8) (5/16 11/16))
```

```lisp
(markov-absorbing-states '((1 0 0) (1/2 0 1/2) (0 0 1)))
;=> (0 2)
```

## Pitfalls

* A transient singleton without a self-loop has period `0` and an empty cycle-length list; this is not an error.
* For a reducible chain `markov-stationary` returns one distribution per closed class, not a mixture.
* `markov-absorption` needs transient states; an irreducible chain returns `(unknown reason)`.
* Symbolic `πP = π` may be unsolvable in closed form: the answer is `(unknown reason)`, never a guess.
* Symbolic `P^n` needs a diagonalizable matrix; otherwise the answer is `(unknown reason)`.
* Floating-point entries are rejected: write exact fractions (`1/2`, not `0.5`).
