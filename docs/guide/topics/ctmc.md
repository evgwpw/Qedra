# Topic: ctmc

Continuous-time Markov chains and birth-death processes with exact arithmetic. A generator `Q` is a square matrix whose off-diagonal entries are non-negative exact numbers and whose rows sum to zero; states are `0 … n-1`. Every answer comes with a certificate: `πQ = 0` with `Σπ = 1`, the embedded jump-chain formula, or detailed balance for a birth-death recurrence. Symbolic systems that cannot be solved in closed form return `(unknown reason)`; counterfeits get `#f` from the check functions.

## Functions

* `(ctmc-generator Q)`: validate and wrap a generator (square, exact numbers, non-negative off-diagonal entries, row sums zero).
* `(ctmc-generator-check Q)`: `#t` if `Q` is a valid generator, `#f` otherwise.
* `(ctmc-stationary Q)`: one stationary distribution `π` per closed class (`πQ = 0`, `Σπ = 1`).
* `(ctmc-stationary-check Q pi)`: substitute `π` into `πQ = 0` and `Σπ = 1`.
* `(ctmc-embedded Q)`: embedded jump chain `P` (`P_ij = Q_ij/(−Q_ii)`, zero diagonal; an absorbing state becomes a self-loop), built and validated through `markov-chain`.
* `(ctmc-embedded-check Q P)`: check the jump-chain formula and `markov-chain-check`.
* `(birth-death-stationary λ μ)`: stationary distribution from `p_n = p_0·∏ λ_{k−1}/μ_k`. Finite process: lists `λ_0 … λ_{N−1}` and `μ_1 … μ_N` (states `0 … N`). Infinite process: expressions in `n`, e.g. `'2` and `'(* n 3)`; recognized geometric and Poisson recurrences only.
* `(birth-death-stationary-check λ μ result)`: normalization and detailed balance `λ_n p_n = μ_{n+1} p_{n+1}`.
* `(birth-death-prob result n)`: `p_n` (finite list or closed formula).

## Examples

```lisp
(ctmc-stationary '((-2 2) (1 -1)))
;=> ((1/3 2/3))
(ctmc-embedded '((-2 2) (1 -1)))
;=> (markov_chain ((0 1) (1 0)))
```

```lisp
(birth-death-stationary '2 '(* n 3))
;=> (birth_death infinite 2 (* n 3) (poisson 2/3))
(birth-death-prob (birth-death-stationary '2 '(* n 3)) 0)
;=> (exp -2/3)
```

## Pitfalls

* A generator uses `Q` (rows sum to zero), not a transition matrix; use `ctmc-embedded` when a discrete chain is wanted.
* An infinite birth-death process is recognized only for a constant ratio (geometric) or ratio `a/n` (Poisson); other recurrences return `(unknown reason)`.
* For a reducible generator `ctmc-stationary` returns one distribution per closed class, not a mixture.
* Floating-point entries are rejected: write exact fractions (`1/2`, not `0.5`).
