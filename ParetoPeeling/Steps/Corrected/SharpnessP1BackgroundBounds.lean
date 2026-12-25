import ParetoPeeling.Steps.Corrected.SharpnessP1DensityUpper
import ParetoPeeling.Steps.Corrected.SharpnessP1BackgroundGeometry

/-! # Fixed background regions for ordered query points -/

open Set MeasureTheory ProbabilityTheory Filter

namespace ParetoPeeling

universe u

/-- The two fixed background regions have chain growth bounded by a quantity
proportional to the square root of the background density. -/
theorem sharpnessP1_smooth_two_background_bounds (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (ε η R D B : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hD : 2 < D) (hB : 0 < B) (hUb : U ⊆ rect (pt (-B) (-B)) (pt B B))
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩
        {z : Plane | z 0 < 1 ∧ z 1 < 1 ∧ (z 0 ≤ -R-ε ∨ z 1 ≤ -1-ε)})).toNat : ℝ) ≤
          2 * Real.sqrt (η * ((2*B) * (2*B))) + δ ∧
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩
        {z : Plane | -1 < z 0 ∧ -1 < z 1 ∧ (1+ε ≤ z 0 ∨ R+ε ≤ z 1)})).toNat : ℝ) ≤
          2 * Real.sqrt (η * ((2*B) * (2*B))) + δ := by
  let Q := rect (pt (-B) (-B)) (pt B B)
  let S := {z : Plane | z 0 < 1 ∧ z 1 < 1 ∧ (z 0 ≤ -R-ε ∨ z 1 ≤ -1-ε)}
  let T := {z : Plane | -1 < z 0 ∧ -1 < z 1 ∧ (1+ε ≤ z 0 ∨ R+ε ≤ z 1)}
  have hmS : MeasurableSet (S ∩ Q) := by
    have hS : MeasurableSet S := by
      dsimp only [S, setOf_and, setOf_or]
      exact (measurableSet_lt (continuous_coord 0).measurable measurable_const).inter
        ((measurableSet_lt (continuous_coord 1).measurable measurable_const).inter
          ((measurableSet_le (continuous_coord 0).measurable measurable_const).union
            (measurableSet_le (continuous_coord 1).measurable measurable_const)))
    exact hS.inter (isClosed_rect _ _).measurableSet
  have hmT : MeasurableSet (T ∩ Q) := by
    have hT : MeasurableSet T := by
      dsimp only [T, setOf_and, setOf_or]
      exact (measurableSet_lt measurable_const (continuous_coord 0).measurable).inter
        ((measurableSet_lt measurable_const (continuous_coord 1).measurable).inter
          ((measurableSet_le measurable_const (continuous_coord 0).measurable).union
            (measurableSet_le measurable_const (continuous_coord 1).measurable)))
    exact hT.inter (isClosed_rect _ _).measurableSet
  have hS := sharpnessP1_smooth_background_chain_scaled_upper hI U hU ε η R D hη hη1
    (pt (-B) (-B)) (pt B B) (by simp; linarith) (by simp; linarith)
    (S ∩ Q) hmS inter_subset_right
    (fun x hx => sharpnessP1_density_eq_background_southwest hε hε1 hD hx.1.1 hx.1.2.1 hx.1.2.2)
    Ω P X hX δ hδ
  have hT := sharpnessP1_smooth_background_chain_scaled_upper hI U hU ε η R D hη hη1
    (pt (-B) (-B)) (pt B B) (by simp; linarith) (by simp; linarith)
    (T ∩ Q) hmT inter_subset_right
    (fun x hx => sharpnessP1_density_eq_background_northeast hε hε1 hD hx.1.1 hx.1.2.1 hx.1.2.2)
    Ω P X hX δ hδ
  have hsupp : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ Q := by
    refine ae_all_iff.2 fun n => ?_
    apply ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.compl ?_).mono
    · intro ω hω
      have : X n ω ⊆ U := by rwa [← Set.sdiff_eq, sdiff_eq_empty] at hω
      exact this.trans hUb
    · rw [poissonIntensity_apply _ _ hU.compl, compl_inter_self]
      simp
  filter_upwards [hS, hT, hsupp] with ω hS hT hsupp
  filter_upwards [hS, hT] with n hS hT
  have hsq : X n ω ∩ (S ∩ Q) = X n ω ∩ S := by
    ext x; simp only [mem_inter_iff]; constructor
    · rintro ⟨hx, hs, _⟩; exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩; exact ⟨hx, hs, hsupp n hx⟩
  have htq : X n ω ∩ (T ∩ Q) = X n ω ∩ T := by
    ext x; simp only [mem_inter_iff]; constructor
    · rintro ⟨hx, hs, _⟩; exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩; exact ⟨hx, hs, hsupp n hx⟩
  rw [hsq] at hS
  rw [htq] at hT
  simp only [pt_zero, pt_one, sub_neg_eq_add, ← two_mul] at hS hT
  exact ⟨hS, hT⟩

end ParetoPeeling
