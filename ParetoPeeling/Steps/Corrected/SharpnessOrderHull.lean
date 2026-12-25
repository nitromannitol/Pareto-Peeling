import ParetoPeeling.Steps.Corrected.SharpnessCompatibility

/-! # Two-quadrant order hull for the constant-density counterexample -/

open Set Filter
open scoped Pointwise

namespace ParetoPeeling

/-- The strict northeast/southwest order hull of a source set. -/
def sharpnessOrderHull (K : Set Plane) : Set Plane :=
  {x | (∃ a ∈ K, a 0 < x 0 ∧ a 1 < x 1) ∧
    (∃ b ∈ K, x 0 < b 0 ∧ x 1 < b 1)}

/-- The two-quadrant order hull is open for every source set. -/
theorem sharpnessOrderHull_isOpen (K : Set Plane) : IsOpen (sharpnessOrderHull K) := by
  have hc (i : Fin 2) : Continuous fun z : Plane => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨⟨a, ha, ha0, ha1⟩, ⟨b, hb, hb0, hb1⟩⟩
  have h0 := (isOpen_lt continuous_const (hc 0)).mem_nhds ha0
  have h1 := (isOpen_lt continuous_const (hc 1)).mem_nhds ha1
  have h2 := (isOpen_lt (hc 0) continuous_const).mem_nhds hb0
  have h3 := (isOpen_lt (hc 1) continuous_const).mem_nhds hb1
  filter_upwards [h0, h1, h2, h3] with y hy0 hy1 hy2 hy3
  exact ⟨⟨a, ha, hy0, hy1⟩, ⟨b, hb, hy2, hy3⟩⟩

/-- The order hull of a bounded source set is bounded. -/
theorem sharpnessOrderHull_isBounded (K : Set Plane) (hK : Bornology.IsBounded K) :
    Bornology.IsBounded (sharpnessOrderHull K) := by
  obtain ⟨C, _, hbound⟩ := hK.exists_pos_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * C, ?_⟩
  rintro x ⟨⟨a, ha, ha0, ha1⟩, ⟨b, hb, hb0, hb1⟩⟩
  have ha0' := (abs_coord_le_norm a 0).trans (hbound a ha)
  have ha1' := (abs_coord_le_norm a 1).trans (hbound a ha)
  have hb0' := (abs_coord_le_norm b 0).trans (hbound b hb)
  have hb1' := (abs_coord_le_norm b 1).trans (hbound b hb)
  have hx0 : |x 0| ≤ C := abs_le.mpr ⟨by linarith [abs_le.mp ha0'], by linarith [abs_le.mp hb0']⟩
  have hx1 : |x 1| ≤ C := abs_le.mpr ⟨by linarith [abs_le.mp ha1'], by linarith [abs_le.mp hb1']⟩
  exact (norm_le_abs_coord_add_abs_coord x).trans (by linarith)

/-- A point outside the hull has a missing strict northeast or southwest
witness in the source set. -/
theorem sharpnessOrderHull_missing (K : Set Plane) {x : Plane}
    (hx : x ∉ sharpnessOrderHull K) :
    (∀ z ∈ K, ¬ (x 0 < z 0 ∧ x 1 < z 1)) ∨
      (∀ z ∈ K, ¬ (z 0 < x 0 ∧ z 1 < x 1)) := by
  by_cases hn : ∃ z ∈ K, x 0 < z 0 ∧ x 1 < z 1
  · right
    intro z hz hzx
    exact hx ⟨⟨z, hz, hzx⟩, hn⟩
  · left
    intro z hz hxz
    exact hn ⟨z, hz, hxz⟩

/-- A missing strict quadrant of the source set also misses the closure of
the order hull. -/
theorem sharpnessOrderHull_missing_closure (K : Set Plane) {x : Plane}
    (hx : x ∉ sharpnessOrderHull K) :
    (∀ z ∈ closure (sharpnessOrderHull K), ¬ (x 0 < z 0 ∧ x 1 < z 1)) ∨
      (∀ z ∈ closure (sharpnessOrderHull K), ¬ (z 0 < x 0 ∧ z 1 < x 1)) := by
  have hc (i : Fin 2) : Continuous fun z : Plane => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
  rcases sharpnessOrderHull_missing K hx with hne | hsw
  · left
    intro z hz hzq
    let Q : Set Plane := {y | x 0 < y 0 ∧ x 1 < y 1}
    have hQ : IsOpen Q := (isOpen_lt continuous_const (hc 0)).inter
      (isOpen_lt continuous_const (hc 1))
    obtain ⟨w, hw, hwΩ⟩ := mem_closure_iff.mp hz Q hQ hzq
    obtain ⟨_, ⟨v, hv, hv0, hv1⟩⟩ := hwΩ
    exact hne v hv ⟨lt_trans hw.1 hv0, lt_trans hw.2 hv1⟩
  · right
    intro z hz hzq
    let Q : Set Plane := {y | y 0 < x 0 ∧ y 1 < x 1}
    have hQ : IsOpen Q := (isOpen_lt (hc 0) continuous_const).inter
      (isOpen_lt (hc 1) continuous_const)
    obtain ⟨w, hw, hwΩ⟩ := mem_closure_iff.mp hz Q hQ hzq
    obtain ⟨⟨v, hv, hv0, hv1⟩, _⟩ := hwΩ
    exact hsw v hv ⟨lt_trans hv0 hw.1, lt_trans hv1 hw.2⟩

/-- At a boundary point, the missing closed quadrant is a supporting flat
cone. This compatibility holds for any source set. -/
theorem sharpnessOrderHull_compatible (φ : PlanarNorm) (p : Plane)
    (hp : p ∈ φ.cornerSet) (hflat : φ.flatCone p = upperRightQuadrant)
    (K : Set Plane) : IsCompatible φ (sharpnessOrderHull K) := by
  have hflat' : φ.flatCone p = {q : Plane | 0 ≤ q 0 ∧ 0 ≤ q 1} := hflat
  have hneg : φ.flatCone (-p) = {q : Plane | q 0 ≤ 0 ∧ q 1 ≤ 0} := by
    rw [PlanarNorm.flatCone_neg, hflat']
    ext q
    simp only [Set.mem_neg, Set.mem_setOf_eq, PiLp.neg_apply, le_neg, neg_zero]
  intro x hx
  rw [(sharpnessOrderHull_isOpen K).frontier_eq] at hx
  obtain ⟨hcl, hnot⟩ := hx
  rcases sharpnessOrderHull_missing K hnot with hne | hsw
  · refine ⟨φ.flatCone p, ⟨?_, ⟨⟨0, ?_, add_zero x⟩, hcl⟩, ?_⟩, p, hp, le_rfl⟩
    · rw [hflat']; exact Prop43Refutation.isConvexCone_UR
    · rw [hflat']; exact ⟨le_rfl, le_rfl⟩
    · rintro y ⟨⟨q, hq, rfl⟩, hycl⟩
      rw [(sharpnessOrderHull_isOpen K).frontier_eq]
      refine ⟨hycl, ?_⟩
      rw [hflat'] at hq
      rintro ⟨_, ⟨z, hz, hz0, hz1⟩⟩
      apply hne z hz
      change x 0 + q 0 < z 0 at hz0
      change x 1 + q 1 < z 1 at hz1
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · refine ⟨φ.flatCone (-p), ⟨?_, ⟨⟨0, ?_, add_zero x⟩, hcl⟩, ?_⟩,
      -p, PlanarNorm.neg_mem_cornerSet_iff.2 hp, le_rfl⟩
    · rw [hneg]; exact Prop43Refutation.isConvexCone_LL
    · rw [hneg]; exact ⟨le_rfl, le_rfl⟩
    · rintro y ⟨⟨q, hq, rfl⟩, hycl⟩
      rw [(sharpnessOrderHull_isOpen K).frontier_eq]
      refine ⟨hycl, ?_⟩
      rw [hneg] at hq
      rintro ⟨⟨z, hz, hz0, hz1⟩, _⟩
      apply hsw z hz
      change z 0 < x 0 + q 0 at hz0
      change z 1 < x 1 + q 1 at hz1
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- A bounded order hull is Pareto efficient for every norm whose flat cone
is the normalized northeast quadrant. -/
theorem sharpnessOrderHull_efficient (φ : PlanarNorm) (p : Plane)
    (hp : p ∈ φ.cornerSet) (hflat : φ.flatCone p = upperRightQuadrant)
    (K : Set Plane) (hb : Bornology.IsBounded (sharpnessOrderHull K)) :
    IsParetoEfficient φ (sharpnessOrderHull K) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    rcases sharpnessOrderHull_missing_closure K hnot with hne | hsw
    · have hmeet := thm21FlatConeNecStep φ (closure (sharpnessOrderHull K))
        hb.isCompact_closure x hx p hp
      obtain ⟨z, hz, hzq⟩ := Set.nonempty_iff_ne_empty.mpr hmeet
      rw [mem_vadd_set_iff_sub_mem, hflat] at hzq
      change z - x ∈ interior nonnegQuadrant at hzq
      rw [interior_nonnegQuadrant] at hzq
      simp only [Set.mem_setOf_eq, PiLp.sub_apply, sub_pos] at hzq
      exact hne z hz hzq
    · have hmeet := thm21FlatConeNecStep φ (closure (sharpnessOrderHull K))
        hb.isCompact_closure x hx (-p) (PlanarNorm.neg_mem_cornerSet_iff.2 hp)
      obtain ⟨z, hz, hzq⟩ := Set.nonempty_iff_ne_empty.mpr hmeet
      rw [mem_vadd_set_iff_sub_mem, PlanarNorm.flatCone_neg,
        ConeReduction.interior_neg_set, Set.mem_neg, hflat] at hzq
      change -(z - x) ∈ interior nonnegQuadrant at hzq
      rw [interior_nonnegQuadrant] at hzq
      simp only [Set.mem_setOf_eq, PiLp.neg_apply, PiLp.sub_apply, neg_pos, sub_neg] at hzq
      exact hsw z hz hzq
  · apply interior_maximal _ (sharpnessOrderHull_isOpen K)
    intro x hx
    exact subset_paretoHull φ _ (subset_closure hx)

/-- A bounded source set produces an open, bounded, efficient, compatible
order hull for any norm with the normalized flat cone. -/
theorem sharpnessOrderHull_domain (φ : PlanarNorm) (p : Plane)
    (hp : p ∈ φ.cornerSet) (hflat : φ.flatCone p = upperRightQuadrant)
    (K : Set Plane) (hK : Bornology.IsBounded K) :
    IsOpen (sharpnessOrderHull K) ∧ Bornology.IsBounded (sharpnessOrderHull K) ∧
      IsParetoEfficient φ (sharpnessOrderHull K) ∧ IsCompatible φ (sharpnessOrderHull K) := by
  have hb := sharpnessOrderHull_isBounded K hK
  exact ⟨sharpnessOrderHull_isOpen K, hb, sharpnessOrderHull_efficient φ p hp hflat K hb,
    sharpnessOrderHull_compatible φ p hp hflat K⟩

end ParetoPeeling
