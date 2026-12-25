import ParetoPeeling.Steps.Thm81.ComparisonSteps
import ParetoPeeling.Steps.Thm81.ConeGeneratorBasis

/-! # Theorem 8.1: cone-boundary vanishing (positivity part of the cone Hamiltonian lemma)

The named input `Thm81ConeBoundaryVanishing` of `Steps/Thm81/ComparisonSteps.lean` holds for every
`d ≥ 2` and every normalized family of cone shapes. The proof is the chain in
`Steps/Thm81/ConeGeneratorBasis.lean`, which follows the cone Hamiltonian lemma: a positive
cone Hamiltonian places `p` in the dual cone, and a nonzero cone vector `q` with `⟪p, q⟫ = 0` lies in a
basis of the cone, where the boundary shape bound makes the normalized pairings arbitrarily small.

The statement is restated in the namespace `ConeBoundary`, because the root name
`ParetoPeeling.HigherDim.thm81ConeBoundaryVanishing_holds` is already declared in `ConeGeneratorBasis.lean`. -/

namespace ParetoPeeling.HigherDim.ConeBoundary

/-- Theorem 8.1 cone-boundary input: for every normalized family in every dimension `d ≥ 2`, a
positive cone Hamiltonian forces strict dual pairing on each nonzero cone vector. -/
theorem thm81ConeBoundaryVanishing_holds : Thm81ConeBoundaryVanishing :=
  ParetoPeeling.HigherDim.thm81ConeBoundaryVanishing_holds

end ParetoPeeling.HigherDim.ConeBoundary
