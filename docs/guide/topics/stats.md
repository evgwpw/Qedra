# Topic: stats

Classical statistics on top of probability distributions, in exact arithmetic where possible. cdf and quantiles of the normal, Student, chi-square and Fisher distributions come with a stated error bound; estimates, confidence intervals and tests return records (lists of `(key value)` pairs) read by `stat-get`. Paired verdicts (the same tasks before and after a change) use McNemar's test, not a comparison of independent proportions.

## Functions

* `(mcnemar-test b c [alpha])`: paired verdicts, `b` gained and `c` lost. Exact two-sided binomial p when `b + c <= 100` (`2 P(Bin(b+c, 1/2) <= min(b,c))`), otherwise chi-square with Edwards correction `(|b-c|-1)^2/(b+c)`, df = 1. Record: `method` (`exact`/`chi2_yates`), `p_value`, `p_value_chi2`, `reject`.
* `(mcnemar-exact-p b c [alternative])`: exact binomial p as a rational; `two_sided`, `less`, `greater`.
* `(mcnemar-check b c result)`: certificate: recomputes p or the statistic by the recorded method; a swapped one-sided result is `#f`.
* `(confint-paired-diff b c n [level])`: exact conditional interval for `(b-c)/n`: Clopper-Pearson for `pi = b/(b+c)`, then `(2 pi - 1)(b+c)/n`; `n` is the total number of pairs.
* `(confint-paired-diff-check b c n result)`: checks the point estimate and both binomial tails at the interval ends.
* `(confint-wilson k n [level])`: Wilson interval for one proportion (exists since PROB.b).
* `(sample-size-paired psi delta [alpha power])`: pairs needed by Connor's formula `n = (z sqrt(psi) + z_beta sqrt(psi - delta^2))^2 / delta^2`; `psi` is the discordant fraction, `delta` the expected difference of proportions. Record has `n`, `n_discordant`, `power_approx`, `power_prev`.
* `(sample-size-paired-check psi delta result)`: power at `n` reaches the target and power at `n-1` does not.
* `(p-adjust ps [method] [alpha])`: multiplicity adjustment, `holm` (family-wise error, default) or `bh` (false discovery rate); `adjusted` keeps the input order.
* `(p-adjust-check ps result)`: adjusted values are in [0,1], sorted adjusted p dominate sorted raw p.
* `(t-test-paired xs ys [alpha])`, `(chi2-gof obs expected [alpha])`: the earlier paired t-test and chi-square goodness-of-fit (PROB.b).

## Examples

```lisp
(mcnemar-exact-p 1 9)
;=> 11/512

(stat-get (mcnemar-test 1 9) 'p_value)
;=> 0.021484375

(stat-get (sample-size-paired 0.2 0.1) 'n)
;=> 155

(stat-get (p-adjust '(0.01 0.04 0.03) 'holm 0.05) 'adjusted)
;=> (0.03 0.06 0.06)
```

## Pitfalls

* Do not feed a McNemar table to a two-sample proportion test: only discordant pairs `b` and `c` carry information; concordant pairs set `n` for the interval.
* The exact binomial branch is used only for `b + c <= 100`; the chi-square branch includes the continuity correction.
* `confint-paired-diff` needs the total `n`, not `b + c`; `b + c > n` is an error.
* `sample-size-paired` needs `0 < |delta| < psi`; a net change larger than the discordant fraction is impossible.
* `p-adjust` uses Holm by default; for screening many subsections BH is the alternative, but say which one was used.
