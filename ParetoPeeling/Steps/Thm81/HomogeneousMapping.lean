import ParetoPeeling.Steps.Thm81.PoissonMapping
import ParetoPeeling.Steps.Thm81.HomogeneousGrid

/-! Linear changes of coordinates for homogeneous Poisson chain bounds. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A linear change of coordinates sends a homogeneous Poisson cloud to a
homogeneous cloud with intensity multiplied by the inverse determinant. -/
theorem poisson_map_homogeneous_linearEquiv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume))
    (A : Space d ≃ₗ[ℝ] Space d) :
    IsPoissonPointProcess P (fun ω => A '' X ω)
      (ENNReal.ofReal (ρ * |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|) • volume) := by
  let e : Space d ≃ᵐ Space d := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det (A : Space d →ₗ[ℝ] Space d) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hmap : Measure.map e (ENNReal.ofReal ρ • (volume : Measure (Space d))) =
      ENNReal.ofReal (ρ * |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|) • volume := by
    rw [Measure.map_smul]
    change ENNReal.ofReal ρ • Measure.map (A : Space d →ₗ[ℝ] Space d) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, smul_smul,
      ENNReal.ofReal_mul hρ]
  have hp := poisson_map_measurableEquiv hX e
  rw [hmap] at hp
  simpa only [e, LinearEquiv.coe_toContinuousLinearEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
    ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.toMeasurableEquiv_coe] using hp

/-- An order-preserving linear normalization transfers the unit-cube
factorial bound to any set mapped into the unit cube. -/
theorem poisson_homogeneous_chain_linear_normalization_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume))
    (A : Space d ≃ₗ[ℝ] Space d) (B : Set (Space d))
    (hB : ∀ x ∈ B, A x ∈ unitGridCube d)
    (hmono : ∀ x ∈ B, ∀ y ∈ B, (∀ j, x j ≤ y j) → ∀ j, A x j ≤ A y j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ B) ∧ (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      (ρ * |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|) ^ r /
        (r.factorial : ℝ) ^ d := by
  have hsub : {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ B) ∧ (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ⊆
      {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
        (∀ i, x i ∈ (A '' X ω) ∩ unitGridCube d) ∧
        (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} := by
    intro ω ⟨x, hinj, hx, horder⟩
    refine ⟨fun i => A (x i), A.injective.comp hinj, ?_, ?_⟩
    · intro i
      exact ⟨⟨x i, (hx i).1, rfl⟩, hB _ (hx i).2⟩
    · intro i j hij
      exact hmono _ (hx i).2 _ (hx j).2 (horder i j hij)
  exact (measureReal_mono hsub).trans
    (poisson_homogeneous_unitCube_chain_le hd _ (mul_nonneg hρ (abs_nonneg _))
      (poisson_map_homogeneous_linearEquiv ρ hρ hX A))

end ParetoPeeling.HigherDim
