import Lake
open Lake DSL

package «pareto-peeling» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "99cfc20cb60d38c947523641e991a84350e77309"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

@[default_target]
lean_lib «ParetoPeeling» where
  globs := #[.andSubmodules `ParetoPeeling]

/-- The standalone challenge and its library solution are built on demand. -/
lean_lib «ParetoPeelingAudit» where
  globs := #[.submodules `ParetoPeelingAudit]
