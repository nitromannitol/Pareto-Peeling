import ParetoPeeling.Steps.Corrected.SharpnessP1CounterexampleContact
import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothProfileBounds
import ParetoPeeling.Steps.Corrected.SharpnessP1PoissonTransport

/-! # Almost-sure strict contact in the transported frame -/

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology

namespace ParetoPeeling

universe u

/-- The normalized almost-sure profile estimates and a sufficiently small
error give an almost-sure strict upper test for every Poisson coupling. -/
theorem sharpnessP1_ae_counterexample_contact (hI : LongestChainBoxInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane)
      (p : Plane) (U : Set Plane) (ε η R : ℝ) (D : ℚ) (B δ : ℝ),
      LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 →
      p ∈ (φ.compLinearEquiv M).cornerSet →
      interior ((φ.compLinearEquiv M).flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1} →
      interior ((φ.compLinearEquiv M).facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1} →
      IsOpen U → Bornology.IsBounded U → sharpnessCore R ⊆ U →
      sharpnessP1_wallOpenPlus D ⊆ U → sharpnessP1_wallOpenMinus D ⊆ U →
      U ⊆ rect (pt (-B) (-B)) (pt B B) →
      0 < ε → ε < 1 → 0 < η → η ≤ 1 → 2 < R →
      8 * (R + 1) < (D : ℝ) → 0 < B → 0 < δ →
      2 * (R + 1) + 1 < c * ((D : ℝ) / 4) →
      Continuous φ.effHamiltonian →
      (1 < φ.effHamiltonian (gradient (fun x => sharpnessProfileTest R (M.symm x)) 0)) →
      ∀ E : ℝ, 0 < E →
      (∀ A : ℕ → Set Plane, (∀ n, (A n).Finite) →
        (∀ y ∈ ball (0 : Plane) (1 / 4 : ℝ),
          (sharpnessLocalProfile R y : EReal) ≤ lowerHalfRelaxedLimit
            (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n)) y ∧
          upperHalfRelaxedLimit (fun n => rescaledHeight (φ.compLinearEquiv M) n
            (M.symm '' A n)) y ≤
            ((sharpnessLocalProfile R y + E : ℝ) : EReal)) →
        ∃ x ∈ M '' ball (0 : Plane) (1 / 4 : ℝ), ∃ ψ : Plane → ℝ,
          (∃ V ∈ 𝓝 x, ∀ y ∈ V, sharpnessP1_smoothDensity ε η R D (M.symm y) =
            sharpnessP1_smoothDensity ε η R D (M.symm x)) ∧
          IsSmoothTestFunctionAt ψ x ∧
          TouchesFromAboveEReal ψ (upperHalfRelaxedLimit
            (fun n => rescaledHeight φ n (A n))) x ∧
          sharpnessP1_smoothDensity ε η R D (M.symm x) < φ.effHamiltonian (gradient ψ x)) →
      2 * Real.sqrt (η * ((2*B) * (2*B))) +
        8 * Real.sqrt (ε * (R+1+ε)) + 5*δ ≤ E →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity (M '' U)
        fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D (M.symm x))) →
      ∀ᵐ ω ∂P, ∃ x ∈ M '' ball (0 : Plane) (1 / 4 : ℝ), ∃ ψ : Plane → ℝ,
        (∃ V ∈ 𝓝 x, ∀ y ∈ V, sharpnessP1_smoothDensity ε η R D (M.symm y) =
          sharpnessP1_smoothDensity ε η R D (M.symm x)) ∧
        IsSmoothTestFunctionAt ψ x ∧
        TouchesFromAboveEReal ψ (upperHalfRelaxedLimit
          (fun n => rescaledHeight φ n (X n ω))) x ∧
        sharpnessP1_smoothDensity ε η R D (M.symm x) < φ.effHamiltonian (gradient ψ x) := by
  obtain ⟨c, hc, hprofile⟩ := sharpnessP1_smooth_ae_profile_bounds.{u} hI
  refine ⟨c, hc, ?_⟩
  intro φ M p U ε η R D B δ hdet hp hflat hfacet hU hUb hcore hpU hmU hbox
    hε hε1 hη hη1 hR hD hB hδ hwide _ _ E _ hcontact herr Ω _ P _ X hX
  have hX' : ∀ n, IsPoissonPointProcess P (fun ω => M.symm '' X n ω)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x) :=
    fun n => sharpnessP1_poisson_inverse_density M hdet hU _ n P (X n) (hX n)
  have hnorm := hprofile (φ.compLinearEquiv M) p U ε η R D B δ hp hflat hfacet
    hU hUb hcore hpU hmU hbox hε hε1 hη hη1 hR hD hB hδ hwide Ω P _ hX'
  have hUb' : Bornology.IsBounded (M '' U) := M.toContinuousLinearEquiv.lipschitz.isBounded_image hUb
  have hf : IsAdmissibleDensity (M '' U) (fun x => sharpnessP1_smoothDensity ε η R D (M.symm x)) := by
    refine ⟨⟨1, fun x _ => (sharpnessP1_smoothDensity_bounds hη1 (M.symm x)).2⟩,
      fun x _ => hη.trans_le (sharpnessP1_smoothDensity_bounds hη1 (M.symm x)).1, ?_⟩
    exact ((sharpnessP1_smoothDensity_contDiff ε η R D).continuous.comp
      M.symm.toContinuousLinearEquiv.continuous).continuousOn
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb' n univ)).mono
      fun ω hω => by simpa only [inter_univ] using hω
  filter_upwards [hnorm, hfin] with ω hω hωfin
  apply hcontact (fun n => X n ω) hωfin
  intro y hy
  obtain ⟨hl, hu⟩ := hω y hy
  exact ⟨hl, hu.trans (EReal.coe_le_coe_iff.2 (by linarith))⟩

end ParetoPeeling
