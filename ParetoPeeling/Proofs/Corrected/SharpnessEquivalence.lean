import ParetoPeeling.Proofs.Corrected.SharpnessPositive
import ParetoPeeling.Proofs.Corrected.SharpnessObstruction

/-! # Reduction of Theorem K to the multi-pair counterexample -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- Once each multi-pair norm has an admissible strict-test counterexample, the
equivalence in Theorem K follows from the one-pair theorem. -/
theorem sharpnessK_equivalence_of_counterexample (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet)
    (hcounter : HasTwoFacetPairs φ → ∃ (U : Set Plane) (f : Plane → ℝ),
      IsOpen U ∧ Bornology.IsBounded U ∧ IsParetoEfficient φ U ∧ IsCompatible φ U ∧
      IsAdmissibleDensity U f ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∃ x ∈ U, ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x ∧
          TouchesFromAboveEReal ψ (upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω))) x ∧
          f x < φ.effHamiltonian (gradient ψ x)) :
    (∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) ↔
      ∀ U f, IsOpen U → Bornology.IsBounded U → IsParetoEfficient φ U →
        IsCompatible φ U → IsAdmissibleDensity U f → SharpnessConvergenceConclusion.{u} φ U f := by
  constructor
  · exact sharpnessK_of_one_pair hI φ hφ
  · intro hall
    apply (sharpness_one_pair_iff_not_two φ hφ).2
    intro htwo
    obtain ⟨U, f, hU, hb, he, hc, hf, hbad⟩ := hcounter htwo
    exact sharpness_not_convergence_of_strict_test φ U f hU hb hf hbad (hall U f hU hb he hc hf)

end ParetoPeeling
