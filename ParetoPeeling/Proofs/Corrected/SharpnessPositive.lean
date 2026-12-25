import ParetoPeeling.Statements.Thm11Sharpness
import ParetoPeeling.Proofs.Corrected.OnePairConvergence

/-! # The positive direction of the sharpness equivalence -/

namespace ParetoPeeling

universe u

/-- A faceted norm has either exactly one opposite pair or at least two. -/
theorem sharpness_one_pair_iff_not_two (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) :
    (∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) ↔ ¬ HasTwoFacetPairs φ := by
  constructor
  · rintro ⟨p, hp, heq⟩ ⟨q, hq, r, hr, hrq, hrnq⟩
    rw [heq] at hq hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq hr
    rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all
  · intro h
    obtain ⟨p, hp⟩ := φ.hasBoundaryFacet_iff_cornerSet_nonempty.1 hφ
    refine ⟨p, hp, Set.Subset.antisymm ?_ ?_⟩
    · intro q hq
      by_contra hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      exact h ⟨p, hp, q, hq, hn.1, hn.2⟩
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact hp
      · exact PlanarNorm.neg_mem_cornerSet_iff.2 hp

/-- The one-pair implication in Theorem K, with the same arbitrary couplings. -/
theorem sharpnessK_of_one_pair (hI : LongestChainBoxInput) (φ : PlanarNorm)
    (hφ : φ.HasBoundaryFacet) (hp : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) :
    ∀ U f, IsOpen U → Bornology.IsBounded U → IsParetoEfficient φ U →
      IsCompatible φ U → IsAdmissibleDensity U f → SharpnessConvergenceConclusion.{u} φ U f := by
  intro U f hU hb he hc hf
  exact thm11OnePair.{u} hI φ U f hφ hp hU hb he hc hf

end ParetoPeeling
