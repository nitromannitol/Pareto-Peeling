import ParetoPeeling.Steps.Corrected.ConstantConvexCovectorBound
import ParetoPeeling.Proofs.Sec1.Hamiltonian
import Mathlib.Data.Real.Pointwise

/-! # Upper bound by the support-function envelope -/

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace ParetoPeeling

universe u

/-- On one event, every convergent sequence of vertices has its rescaled
height limsup bounded by the constant-density support envelope. -/
theorem ae_constant_convergent_height_envelope_bound (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (c : ℝ) (hc : 0 < c) (hconst : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ x ∈ closure U, ∀ y : ℕ → Plane, Tendsto y atTop (𝓝 x) →
      limsup (fun n : ℕ => (height φ (X n ω) (y n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        ENNReal.ofReal (constantConvexEnvelope φ U c x) := by
  obtain ⟨ξ, hξ⟩ := φ.exists_effHamiltonian_pos hφ
  letI : Nonempty {ξ : Plane // 0 < φ.effHamiltonian ξ} := ⟨⟨ξ, hξ⟩⟩
  filter_upwards [ae_constant_convergent_height_covector_bound hI φ U f hU hUb hf c hc hconst Ω P X hX]
    with ω hω
  intro x hx y hy
  let G : {ξ : Plane // 0 < φ.effHamiltonian ξ} → ℝ := fun q =>
    (constantConvexSupport (closure U) q.1 - ⟪q.1, x⟫_ℝ) / Real.sqrt (φ.effHamiltonian q.1)
  have heq : constantConvexEnvelope φ U c x = ⨅ q, Real.sqrt c * G q := by
    unfold constantConvexEnvelope
    have hrange : (fun q : Plane => (constantConvexSupport (closure U) q - ⟪q, x⟫_ℝ) /
        Real.sqrt (φ.effHamiltonian q)) '' {q | 0 < φ.effHamiltonian q} = Set.range G := by
      ext z
      simp only [mem_image, mem_setOf_eq, mem_range]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩
      · rintro ⟨⟨q, hq⟩, rfl⟩
        exact ⟨q, hq, rfl⟩
    rw [hrange, sInf_range]
    exact Real.smul_iInf_of_nonneg (Real.sqrt_nonneg c) G
  rw [heq, ENNReal.ofReal_iInf]
  apply le_iInf
  intro q
  exact hω q.1 q.2 x hx y hy

end ParetoPeeling
