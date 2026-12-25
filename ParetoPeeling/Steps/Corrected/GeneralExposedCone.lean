import ParetoPeeling.Proofs.Sec4.Prop43Conditional

/-! # Exposed-cone upper inequality

The estimate is restricted to a flat cone with a strict global backward drop;
no unrestricted subsolution property is asserted.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

namespace ParetoPeeling

universe u

/-- On one probability-one event, every upper test with a strict backward
cone drop satisfies the corresponding flat-cone Hamiltonian inequality. -/
theorem ae_exposedCone_upper_inequality
    (hI : LongestChainBoxInput) (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
      TouchesFromAboveEReal ψ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
      ∀ p ∈ φ.cornerSet, 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ →
      0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ →
      BackwardConeDrop φ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ p →
      ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ ≤
        cross (φ.flatW p) (φ.flatV p) * f x₀ := by
  choose! g hg0 hgM hgloc hgval hgmap using fun p (hp : p ∈ φ.cornerSet) =>
    prop61ImageIntensityStep_holds φ p hp U f hU hf
  have hY : ∀ p ∈ φ.cornerSet, ∀ n : ℕ, IsPoissonPointProcess P
      (fun ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)
      (poissonIntensity Set.univ fun z => (n : ℝ) * g p z) := fun p hp n => by
    rw [← hgmap p hp n]
    exact (hX n).image (lemma42LinearBijectionStep_holds φ p hp).1 (lemma42LinearBijectionStep_holds φ p hp).2
  have h32 := (ae_ball_iff φ.countable_cornerSet).2 fun p hp =>
    prop32 hI (g p) (hg0 p hp) (hgloc p hp) Ω P
      (fun n ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω) (hY p hp)
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [h32, hsub, hfin] with ω h32ω hsubω hfinω
  intro x₀ hx₀ ψ hψ htouch p hp hα hβ hdrop
  obtain ⟨hw1, hv1, hQ⟩ := isExtremalPair_flatCone hp
  apply Prop43Conditional.mul_le_cross_mul_of_backwardConeDrop
    (u := fun n => rescaledHeight φ n (X n ω)) hU hUb hf hfinω hsubω
    (fun n y => rfl) hw1 hv1 (ConeReduction.cross_flatW_flatV_pos hp) ?_
    (hgval p hp) (h32ω p hp) hx₀ hψ.differentiableAt htouch hα hβ
  · intro q hq hq0
    exact hdrop q (by rw [hQ]; exact hq) hq0
  · intro n L y
    have hh := Prop43Conditional.height_le_add_longestChain (hfinω n) hp L y
    rw [hQ] at hh
    exact hh

end ParetoPeeling
