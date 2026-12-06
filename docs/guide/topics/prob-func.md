# Topic: prob-func

Distributions of functions of independent random variables, in exact arithmetic. A distribution is data (`(normal_dist 0 1)`, `(uniform_dist 0 1)`, `(density_dist f x a b)`, `(table_dist vs ps)`); the result is again a distribution, `(unknown reason)` when the chosen exact method cannot produce a normalized density. Every answer carries a certificate: normalization, first two moments computed independently (additivity of means and variances for a sum; `E[XY] = EX·EY` for a product; moments from the product CDF for max/min; `E[g(X)]` for a transform), and exact parameters when the result is a known family. A counterfeit (wrong parameter, wrong density, `F_max = ΣF_i`, Cauchy with a second moment) gives `#f` in the check function.

## Functions

* `(dist-sum d1 d2)`, `(dist-sum-check d1 d2 result)`: convolution; continuous positive supports by `integrate`, finite discrete by `sum`. Known results: normal + normal, exponential(λ) + exponential(λ) → gamma(2, λ), Poisson + Poisson, binomial + binomial with the same `p`, equal uniforms → triangular. Different exponential rates give a `density_dist`.
* `(dist-product d1 d2)`, `(dist-product-check d1 d2 result)`: Mellin convolution for positive bounded supports, e.g. U(0,1)·U(0,1) has density `−log z` on [0,1].
* `(dist-quotient d1 d2)`, `(dist-quotient-check d1 d2 result)`: `f_Z(z) = ∫ t f_X(zt) f_Y(t) dt`; two standard normals give `(cauchy_dist 0 1)` (mean and variance do not exist).
* `(dist-max d n)`, `(dist-max-check …)`: maximum of `n` iid variables or a list; `F_max = ∏F_i` (iid: `F^n`). Max of `n` uniforms on [0,1] is `beta(n,1)`.
* `(dist-min d n)`, `(dist-min-check …)`: minimum; `F_min = 1 − ∏(1−F_i)`. Min of `n` exponentials(λ) is exponential(nλ).
* `(dist-transform d g x)`, `(dist-transform-check d g x result)`: density by inverse roots, `f(g⁻¹(y))·|(g⁻¹)′(y)|`. `X²` for a standard normal is `chi2(1)`; a square of a uniform is a `density_dist`.
* `(triangular-dist a b c)`, `(cauchy-dist m s)`: triangular on [a,c] with mode b; Cauchy with location and scale (no mean/variance).

## Examples

```lisp
(dist-sum (uniform-dist 0 1) (uniform-dist 0 1))
;=> (triangular_dist 0 1 2)

(dist-sum (exponential-dist 2) (exponential-dist 2))
;=> (gamma_dist 2 2)

(dist-sum (poisson-dist 2) (poisson-dist 3))
;=> (poisson_dist 5)

(dist-product (uniform-dist 0 1) (uniform-dist 0 1))
;=> (density_dist (* -1 (log z)) z 0 1)

(dist-quotient (normal-dist 0 1) (normal-dist 0 1))
;=> (cauchy_dist 0 1)

(dist-max (uniform-dist 0 1) 3)
;=> (beta_dist 3 1)

(dist-min (exponential-dist 2) 3)
;=> (exponential_dist 6)

(dist-transform (normal-dist 0 1) '(^ x 2) 'x)
;=> (chi2_dist 1)
```

## Pitfalls

* Only exact parameters are used; a result that cannot be normalized exactly is `(unknown reason)`, not a fitted density.
* `dist-transform` needs a variable as the third argument; non-monotone `g` uses all roots found by `solve` that lie in the support.
* Max/min of a list of unrelated distributions may stay unevaluated; the certificate checks the CDF at sample points and the first two moments from the CDF.
* Cauchy has no mean or variance: `dist-mean` and `dist-variance` raise an error, and a check with a Cauchy moment is `#f`.
