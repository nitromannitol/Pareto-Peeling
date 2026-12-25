import ParetoPeeling.Steps.Corrected.GeneralFourWitness
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution

/-! # Ascent directions in three cones -/

open Set Filter
open scoped Pointwise Topology InnerProductSpace

namespace ParetoPeeling

/-- A covector strictly decreasing along both generators is positive in each
of the other three open cones. -/
theorem exists_three_ascent_cones {φ : PlanarNorm} {p g : Plane} (hp : p ∈ φ.cornerSet)
    (hw : ⟪g, φ.flatW p⟫_ℝ < 0) (hv : ⟪g, φ.flatV p⟫_ℝ < 0) :
    ∃ a c d : Plane,
      a ∈ -interior (φ.flatCone p) ∧ 0 < ⟪g, a⟫_ℝ ∧
      c ∈ interior (φ.facetCone p) ∧ 0 < ⟪g, c⟫_ℝ ∧
      d ∈ -interior (φ.facetCone p) ∧ 0 < ⟪g, d⟫_ℝ := by
  let w := φ.flatW p
  let v := φ.flatV p
  let R := -⟪g, w⟫_ℝ
  let S := -⟪g, v⟫_ℝ
  have hR : 0 < R := by dsimp [R, w]; linarith
  have hS : 0 < S := by dsimp [S, v]; linarith
  let t := min (R / (2 * S)) (S / (2 * R))
  have ht : 0 < t := lt_min (div_pos hR (by positivity)) (div_pos hS (by positivity))
  have htR : t * S ≤ R / 2 := by
    have h := min_le_left (R / (2 * S)) (S / (2 * R))
    dsimp [t]
    apply le_trans (mul_le_mul_of_nonneg_right h hS.le)
    field_simp
    rfl
  have htS : t * R ≤ S / 2 := by
    have h := min_le_right (R / (2 * S)) (S / (2 * R))
    dsimp [t]
    apply le_trans (mul_le_mul_of_nonneg_right h hR.le)
    field_simp
    rfl
  have hk : 0 < cross w v := ConeReduction.cross_flatW_flatV_pos hp
  unfold cross at hk
  refine ⟨-(w + v), -w + t • v, t • w - v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.mem_neg]
    simp only [neg_neg]
    apply ConeReduction.mem_interior_flatCone_of_cross hp
    · dsimp [w, v] at hk ⊢
      simp only [cross, PiLp.add_apply]
      nlinarith
    · dsimp [w, v] at hk ⊢
      simp only [cross, PiLp.add_apply]
      nlinarith
  · simp only [inner_neg_right, inner_add_right]
    dsimp [R, S, w, v] at hR hS
    linarith
  · apply ConeReduction.mem_interior_facetCone_of_cross hp
    · dsimp [w, v] at hk ⊢
      simp only [cross, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · dsimp [w, v] at hk ⊢
      simp only [cross, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  · simp only [inner_add_right, inner_neg_right, real_inner_smul_right]
    dsimp [R, S] at htR hR
    nlinarith
  · rw [Set.mem_neg]
    apply ConeReduction.mem_interior_facetCone_of_cross hp
    · dsimp [w, v] at hk ⊢
      simp only [cross, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · dsimp [w, v] at hk ⊢
      simp only [cross, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  · simp only [inner_sub_right, real_inner_smul_right]
    dsimp [R, S] at htS hS
    nlinarith

/-- A differentiable function decreasing on both cone generators has three
strictly higher witnesses around the query in the other three cones. -/
theorem exists_three_high_cone_witnesses {φ : PlanarNorm} {p y : Plane}
    {b : Plane → ℝ} (hp : p ∈ φ.cornerSet) (hb : DifferentiableAt ℝ b y)
    (hw : ⟪gradient b y, φ.flatW p⟫_ℝ < 0)
    (hv : ⟪gradient b y, φ.flatV p⟫_ℝ < 0) :
    ∃ a c d : Plane,
      a ∈ y +ᵥ -interior (φ.flatCone p) ∧ b y < b a ∧
      c ∈ y +ᵥ interior (φ.facetCone p) ∧ b y < b c ∧
      d ∈ y +ᵥ -interior (φ.facetCone p) ∧ b y < b d := by
  obtain ⟨a, c, d, ha, hap, hc, hcp, hd, hdp⟩ := exists_three_ascent_cones hp hw hv
  have h1 := prop61AscentStep_holds b y a hb hap
  have h2 := prop61AscentStep_holds b y c hb hcp
  have h3 := prop61AscentStep_holds b y d hb hdp
  have hex : ∃ t : ℝ, 0 < t ∧ b y < b (y + t • a) ∧
      b y < b (y + t • c) ∧ b y < b (y + t • d) := by
    have h : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < t ∧ b y < b (y + t • a) ∧ b y < b (y + t • c) ∧ b y < b (y + t • d) := by
      filter_upwards [self_mem_nhdsWithin, h1, h2, h3] with t ht h1 h2 h3
      exact ⟨ht, h1, h2, h3⟩
    exact h.exists
  obtain ⟨t, ht, h1, h2, h3⟩ := hex
  refine ⟨y + t • a, y + t • c, y + t • d, ?_, h1, ?_, h2, ?_, h3⟩
  · rw [mem_vadd_set_iff_sub_mem, add_sub_cancel_left, Set.mem_neg] at *
    have h := ConeReduction.cross_of_mem_interior_flatCone hp ha
    apply ConeReduction.mem_interior_flatCone_of_cross hp
    · rw [← smul_neg, cross_smul_right]; exact mul_neg_of_pos_of_neg ht h.1
    · rw [← smul_neg, cross_smul_right]; exact mul_pos ht h.2
  · rw [mem_vadd_set_iff_sub_mem, add_sub_cancel_left]
    have h := ConeReduction.cross_of_mem_interior_facetCone hp hc
    apply ConeReduction.mem_interior_facetCone_of_cross hp
    · rw [cross_smul_right]; exact mul_pos ht h.1
    · rw [cross_smul_right]; exact mul_pos ht h.2
  · rw [mem_vadd_set_iff_sub_mem, add_sub_cancel_left, Set.mem_neg] at *
    have h := ConeReduction.cross_of_mem_interior_facetCone hp hd
    apply ConeReduction.mem_interior_facetCone_of_cross hp
    · rw [← smul_neg, cross_smul_right]; exact mul_pos ht h.1
    · rw [← smul_neg, cross_smul_right]; exact mul_pos ht h.2

end ParetoPeeling
