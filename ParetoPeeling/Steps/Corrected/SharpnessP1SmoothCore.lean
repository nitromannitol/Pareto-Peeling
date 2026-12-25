import ParetoPeeling.Steps.Corrected.SharpnessP1ConstantRestriction
import ParetoPeeling.Steps.Corrected.SharpnessP1OpenRectangle

/-! # Constant-intensity core of the smooth sharpness cloud -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ParetoPeeling

universe u

/-- The core restriction of the smooth cloud is a constant-density cloud. -/
theorem sharpnessP1_smooth_core_poisson {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Plane} {U : Set Plane} {ε η R D c : ℝ}
    (hε : 0 < ε) (hcore : sharpnessCore R ⊆ U)
    (hX : IsPoissonPointProcess P X
      (poissonIntensity U fun x => c * sharpnessP1_smoothDensity ε η R D x)) :
    IsPoissonPointProcess P (fun ω => X ω ∩ sharpnessCore R)
      (poissonIntensity (sharpnessCore R) fun _ => c) := by
  have heq : sharpnessCore R = rect (pt (-R) (-1)) (pt 1 R) := by
    ext x
    simp [sharpnessCore, rect]
  apply sharpnessP1_smoothDensity_poisson_restrict hε hX
    (heq ▸ (isClosed_rect _ _).measurableSet) hcore
  exact fun x hx => Or.inl (Or.inl hx)

/-- The scaled longest chain inside the core has the same upper bound as for
constant density one, even when the density varies elsewhere. -/
theorem sharpnessP1_smooth_core_chain_scaled_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (ε η R D : ℝ) (hε : 0 < ε) (hR : 2 < R)
    (hcore : sharpnessCore R ⊆ U)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ sharpnessCore R)).toNat : ℝ) ≤
        2 * (R + 1) + δ := by
  have heq : sharpnessCore R = rect (pt (-R) (-1)) (pt 1 R) := by
    ext x
    simp [sharpnessCore, rect]
  have hm : MeasurableSet (sharpnessCore R) := heq ▸ (isClosed_rect _ _).measurableSet
  have hY : ∀ n, IsPoissonPointProcess P (fun ω => X n ω ∩ sharpnessCore R)
      (poissonIntensity (sharpnessCore R) fun _ => (n : ℝ)) := fun n =>
    sharpnessP1_smooth_core_poisson hε hcore (hX n)
  simpa only [inter_assoc, inter_self] using
    sharpnessP1_core_chain_scaled_upper hI (sharpnessCore R) hm R hR Ω P
      (fun n ω => X n ω ∩ sharpnessCore R) hY δ hδ

/-- Every open rectangle contained in the core has its constant-density
longest-chain limit for the smooth cloud. -/
theorem sharpnessP1_smooth_core_rectangle_limit (hI : LongestChainBoxInput)
    (U : Set Plane) (ε η R D : ℝ) (hε : 0 < ε)
    (hcore : sharpnessCore R ⊆ U) (a b : Plane)
    (ha : a 0 < b 0) (hb : a 1 < b 1)
    (hsub : {z : Plane | a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 < z 1 ∧ z 1 < b 1} ⊆
      sharpnessCore R)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((longestChain (X n ω ∩
        {z : Plane | a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 < z 1 ∧ z 1 < b 1})).toNat : ℝ))
      atTop (𝓝 (2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)))) := by
  have heq : sharpnessCore R = rect (pt (-R) (-1)) (pt 1 R) := by
    ext x
    simp [sharpnessCore, rect]
  have hm : MeasurableSet (sharpnessCore R) := heq ▸ (isClosed_rect _ _).measurableSet
  have hbound : Bornology.IsBounded (sharpnessCore R) := by
    rw [heq]
    exact (isCompact_rect _ _).isBounded
  have hY : ∀ n, IsPoissonPointProcess P (fun ω => X n ω ∩ sharpnessCore R)
      (poissonIntensity (sharpnessCore R) fun _ => (n : ℝ)) := fun n =>
    sharpnessP1_smooth_core_poisson hε hcore (hX n)
  simpa only [inter_assoc, inter_eq_right.mpr hsub] using
    sharpnessP1_open_rectangle_chain_limit hI (sharpnessCore R) hm hbound a b ha hb hsub
      Ω P (fun n ω => X n ω ∩ sharpnessCore R) hY

end ParetoPeeling
