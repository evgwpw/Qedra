# Topic: queue

M/M queues in exact arithmetic (integer and rational `λ`, `μ`; integer `c`, `K`). Every answer carries a certificate: Little's law (`L = λW`, `Lq = λWq`), Erlang C equals the stationary tail `Σ_{n≥c} p_n`, the M/M/c/K balance equations, and the sizing check at `c` and `c − 1`. Counterfeits (a `Wq` for `c − 1`, a wrong `pK`, an answer with `ρ ≥ 1`) give `#f` in the check function; no answer is returned without a passed check. If `ρ ≥ 1`, the producer returns `(unknown reason)` instead of a fictitious stationary result.

## Functions

* `(queue-mm1 λ μ)`: `(mm1 λ μ ρ L Lq W Wq)` with `ρ = λ/μ`, `L = ρ/(1−ρ)`, `Lq = ρ²/(1−ρ)`, `W = 1/(μ−λ)`, `Wq = ρ/(μ−λ)`.
* `(queue-mm1-check λ μ result)`: formulas, Little's law, and `ρ < 1`.
* `(queue-mmc λ μ c)`: `(mmc λ μ c a ρ C Lq Wq W L)` with `a = λ/μ`, `ρ = a/c`, Erlang C `C = P(wait)`, `Lq = Cρ/(1−ρ)`, `Wq = Lq/λ`, `W = Wq + 1/μ`, `L = Lq + a`.
* `(queue-mmc-check λ μ c result)`: `C = Σ_{n≥c} p_n`, `Σp = 1`, Little's law, and `ρ < 1`.
* `(queue-mmck λ μ c K)`: `(mmck λ μ c K a p0 probs pK L Lq W Wq λeff)`; `pK` is the rejection probability and `λeff = λ(1 − pK)`.
* `(queue-mmck-check λ μ c K result)`: normalization, detailed balance, `pK`, `Lq`, `L`, `Wq`, `W`, and Little with `λeff`.
* `(queue-mminf λ μ)`: `(mminf λ μ a L Lq W Wq)` with `a = λ/μ`, `L = a`, `W = 1/μ`, `Lq = Wq = 0`.
* `(queue-mminf-check λ μ result)`: Little and the relations `L = a`, `W = 1/μ`, `Lq = Wq = 0`.
* `(queue-servers λ μ target kind)`: smallest `c` satisfying the target; result `(servers λ μ kind target c metric)`. `kind` is `wait` (`P(wait) ≤ target`) or `wq` (`Wq ≤ target`).
* `(queue-servers-check λ μ target kind result)`: the target holds at `c`, fails at `c − 1` (for `c = 1` only the first part).

## Examples

```lisp
(queue-mm1 3 4)
;=> (mm1 3 4 3/4 3 9/4 1 3/4)

(queue-mmc 3 2 2)
;=> (mmc 3 2 2 3/2 3/4 9/14 27/14 9/14 8/7 24/7)

(nth (queue-mmck 2 3 1 4) 8)
;=> 16/211

(queue-mminf 3 2)
;=> (mminf 3 2 3/2 3/2 0 1/2 0)

(queue-servers 10 3 1/5 'wait)
;=> (servers 10 3 wait 1/5 6 3125/21084)
```

## Pitfalls

* `ρ = λ/(cμ) ≥ 1` means no stationary regime; `queue-mmc` and `queue-mm1` return `(unknown reason)`, not a negative `Wq`.
* `queue-mmck` is valid for any `ρ` but requires `K ≥ c`.
* `queue-servers` returns the smallest `c`; a larger `c` must fail the check even if its metric also meets the target.
* `wait` and `wq` are different targets: pass the kind explicitly.
* λ and μ must be exact numbers; floating point is rejected.
