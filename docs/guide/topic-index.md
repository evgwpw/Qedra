# Topic index

One line per topic: `guide` with `topic=NAME` returns the card (5-15 functions, signatures, runnable examples, pitfalls). Names from other systems (`DSolve`, `FactorInteger`, ...) work as topics too, see `synonyms`. To find a function by name or words use `code` with `kind: "search"`.

* `algebra`: `simplify`, `expand`, `factor`, `together`, `apart`, `trigsimp`, `combsimp`, radicals, pattern matching, user rules.
* `solve`: `solve` for equations and systems, `solve-check`, `root-of`, real roots, resultants.
* `calculus`: `diff`, `limit` (Gruntz), `series`, `taylor`; Lisp argument order.
* `integration`: `integrate`, definite integrals, Risch verdicts (`nonelementary`), special functions, `int-check`, `int-check-how` (чем доказано: `simplify`/`together`/`numeric`), `int-check-rubi`, `int-check-rubi-how` (порядок проверки для движка Rubi: `simplify` → численно → `together`), `int-num`.
* `definite`: improper definite integrals (`definite-integral`, `definite-convergence`, `definite-check`): residues, Jordan, tables, proven divergence, certificates.
* `ode`: `dsolve` (general solution and Cauchy problem), `dsolve-check`, solution record accessors.
* `pde`: partial differential equations: classification (type, order, linearity), checking a given answer `pdsolve-check` (`u = F(x - ct) + G(x + ct)`, conditions), tool `math` with `pde_check`.
* `pde-bvp`: boundary data: Neumann/Robin, `g(t)`, sources (Duhamel), Poisson in a rectangle/disc/ball, insulated disc (zeros of J₁), sphere data (Y_lm), φ-dependence with J_m, heat in a ball, half-line with g(t), f(x).
* `pde-green`: Green's functions: fundamental solutions, reflections, Sturm-Liouville (`green-sl`), bilinear series, certificates.
* `pde-similarity`: similarity solutions (scaling group, reduction to an ODE) and the biharmonic equation (polynomials, radial, Airy).
* `variational`: calculus of variations: Euler-Lagrange, Euler-Poisson and PDE equations, Beltrami and other first integrals, natural boundary conditions, Noether.
* `transforms`: Laplace transform and its inverse (`laplace`, `inverse-laplace`), `laplace-check`, `convolve`, `heaviside`, `dirac`; ODEs, systems and Volterra equations by Laplace (`laplace-dsolve`, `laplace-dsolve-system`, `laplace-volterra`), transfer functions (`transfer-function`, `stable?`).
* `ztransform`: Z-transform and inverse (`ztransform`, `inverse-ztransform`, `ztransform-check`), linear recurrences by Z (`zsolve`, `zsolve-check`).
* `fourier`: Fourier transform and inverse (`fourier`, `inverse-fourier`, `fourier-check`), convention `e^(-i w t)`.
* `sums`: `sum` (Gosper, Zeilberger), recurrences (`rsolve`), products, C-finite sequences and identity proofs.
* `linear-algebra`: matrices, `det`, `inv`, eigen, Jordan form, `mat-exp`, tool `linear-algebra`.
* `markov`: finite Markov chains: communicating classes, periods, stationary distributions, absorption, `P^n`, certificates.
* `ctmc`: continuous-time generators, stationary distributions, embedded jump chains, birth-death processes.
* `queue`: M/M queues: M/M/1, M/M/c (Erlang C), M/M/c/K, M/M/∞, server sizing, Little's law certificates.
* `prob-func`: functions of independent random variables: sum (convolution), product, quotient, max/min, monotone transform g(X); known results recognized (gamma, beta, chi-square, Cauchy); normalization and moment certificates.
* `stats`: paired verdicts (exact McNemar and chi-square with correction), paired-difference and Wilson intervals, paired sample size, Holm/BH p adjustment, t and chi-square tests.
* `polynomials`: GCD, factoring over algebraic fields, Groebner bases, generic fields (`field-*`, `fp-*`).
* `number-theory`: primes and certificates, modular arithmetic, Pell, finite fields GF(p^n).
* `curves`: plane curves: singular points, genus, parametrization, Puiseux series.
* `plots`: SVG plots (explicit, parametric, polar, implicit) and `plot-info`.
* `numerics`: certified intervals, root isolation, certified integrals and sums.
* `constants`: proved zero tests and relations for constants (`const-zero?`, `const-relations`, `const-class`): `log 6 = log 2 + log 3`, `unknown` instead of guesses.
* `optimization`: critical points, Lagrange, linear and integer programming, dynamic programming.
* `inequalities`: polynomial inequalities `p >= 0` with checkable certificates: sums of squares (Gram matrix), AM-GM, intervals, counterexamples (`prove-nonneg`, `sos-check`).
* `specfun`: Gamma, B, psi and hypergeometric pFq: exact values, recurrence and reflection with conditions, `hyperexpand`, Gauss and Chu-Vandermonde sums, numeric certificates (`specfun-simplify`, `hyperexpand`, `specfun-check`).
* `orthopoly`: Hermite, Laguerre, associated Legendre, spherical harmonics, Kummer M/U and Whittaker functions: exact forms, numbers, derivatives, equation and orthogonality certificates.
* `angular-momentum`: Clebsch-Gordan, Wigner 3j/6j/9j and D functions: exact `c*sqrt(s)`, selection rules, certificates.
* `forms`: differential forms, vector calculus, Stokes check, Hodge star for a metric.
* `tensors`: abstract tensor expressions `(R (up a) (down b) ...)`: index check, dummies, `g`/`delta`, slot symmetries, components.
* `killing`: Lie derivative of vectors, forms and tensors, Killing equations and their solution (vector fields with exact check, dimension bound), Lie algebra of symmetries, first integrals of geodesics.
* `domains`: declarations, intervals, finite sets, three-valued logic.
* `steps`: step-by-step solutions, reading the step tree.
* `units`: quantities with units, `convert`, `dimension-check`, Buckingham pi groups, `dimensional-solve`.
* `synonyms`: names from other systems (Maple, Maxima) and from the original Rubi language mapped to our functions and topics.
