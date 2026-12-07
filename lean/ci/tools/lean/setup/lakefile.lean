import Lake
open Lake DSL

-- LEAN.L2: проект проверки .lean из lean/catalog. Версии — пин пары
-- (lean-toolchain: v4.36.0, mathlib rev fc4f59e5…; тег mathlib v4.36.0).
package qedraLean

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
