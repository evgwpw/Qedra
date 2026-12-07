# CAS guide for LLMs: moved

The guide for LLMs is now served on demand in small pieces (step GD.2), not as one long file:

* **Core** (input languages, reading `status` / `conditions` / `certificate`, which tool when, list of topics): `docs/guide/core.md`; MCP tool `guide` without arguments, MCP resource `lisp://guide`, command `Lisp.exe --guide`.
* **Topic cards** (5-15 functions with exact signatures, runnable examples, pitfalls): `docs/guide/topics/NAME.md`; MCP tool `guide` with `topic=NAME`, command `Lisp.exe --guide NAME`.
* **Synonyms** (names from other systems (Maple, Maxima) and from the original Rubi language, plus our tool names mapped to topics, for example `DSolve` gives the card `ode`): `docs/guide/synonyms.md`; `guide` with `topic=DSolve` returns the right card.

## Partial differential equations (steps PDE.0-8)

Cards: `pde` (dispatcher, characteristics, d'Alembert, transforms, separation, disc/ball), `pde-bvp` (boundary data), `pde-green` (Green's functions), `pde-similarity` (similarity, biharmonic).

* **Posing.** `pdsolve(equation, u(x,t), conditions..., [x, 0, L], [t, 0, inf])`. The unknown is `u(x,t)`; subscripts `u_t`, `u_xx` are derivatives of the declared unknown only inside the PDE calls (elsewhere `u_xx` is an ordinary name). Conditions: `u(0,t) = 0`, `u(x,0) = f(x)`, `u_x(L,t) = 0`, `u_x(1,t) + 2*u(1,t) = 0` (Robin), `u_t(x,0) = g(x)`, `bounded(u(x,t), x = 0)`, `u(x,0) = dirac(x)`; domains `[x, a, b]`, `inf`, polar/spherical names `(r, phi)`, `(r, theta, phi)` by the variable names. `terms = N` gives a partial sum of a series.
* **One call, many methods.** `pdsolve` tries characteristics, d'Alembert, Laplace/Fourier transforms, separation of variables (segment, rectangle), disc/ball/cylinder (Bessel, Legendre), Green's functions (point sources, `-u'' = f`), similarity. Nothing applies: `status unknown` with `hint`/`comment`, never "no solution"; provably contradictory conditions: `inconsistent`.
* **Reading the answer.** `pde_solutions(r)` is the vector of equations, `pde_status(r)`, `pde_field(r, "check")`. Certificate: `true` exact, `numeric` at sample points, `partial` for a series or integral answer (the general term and the conditions are checked, the data by projections or quadrature; this is not a proof of convergence), `false` a proven mismatch (such an answer is never returned), `unknown` the check could not decide. `steps(pdsolve(...))` prints the classification, the method step (before => after) and the check step.
* **Checking someone else's answer** (the second main use): `pdsolve_check(equation, u(x,t) = answer, u(x,t), conditions...)` gives `true`, `numeric`, `partial`, `false`, `unknown`; arbitrary functions `F(x - c*t)` and series `sum(..., n, 1, inf)` are accepted; a point source `-dirac(x)*dirac(y)*dirac(z)` also checks the normalization.
* **Typical mistakes.** Burgers is valid only for `t < t*` (read `conditions`); wave answers assume `c > 0`; Neumann problems are solved up to the constant `C1`; data inconsistent with the boundary (`phi(0) != 0` for Dirichlet) is listed in `conditions`; a nonlinear equation outside Burgers and Barenblatt is `unknown`, not an error.

With `certificate: true` on `math`/`evaluate` the last `dsolve`/`ode_check`/`pdsolve`/`pde_check` call returns a certificate of kind `ode`/`pde` (residual after substitution and a verdict per condition).

Command line: `qedra --help` lists all modes; `--version` prints the release, `--sandbox [--allow-dir DIR]...` limits `load`/`load-math` in every mode (details in `docs/mcp.md`).

The files are embedded into the assembly; the tests in `tests/Lisp.Tests/GuideTests.fs` check sizes, that every function named in a card exists, that every example runs and prints what the card says, and that every exported function of the library is either mentioned in a card or listed in `docs/guide/not-covered.txt`.
