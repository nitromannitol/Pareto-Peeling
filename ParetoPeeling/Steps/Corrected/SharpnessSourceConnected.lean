import ParetoPeeling.Steps.Corrected.SharpnessConnected

/-! # Connectedness of the four-piece sharpness source -/

open Set

namespace ParetoPeeling

/-- Four convex pieces, each meeting the interior of a common connector,
have a connected strict order hull. -/
theorem sharpnessOrderHull_connected_four_pieces {S A B C : Set Plane}
    (hS : Convex ℝ S) (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C)
    (hSC : (interior C ∩ interior S).Nonempty)
    (hAC : (interior C ∩ interior A).Nonempty)
    (hBC : (interior C ∩ interior B).Nonempty) :
    IsConnected (sharpnessOrderHull (S ∪ A ∪ B ∪ C)) := by
  let O := ((interior C ∪ interior S) ∪ interior A) ∪ interior B
  have hnC : (interior C).Nonempty := hSC.mono inter_subset_left
  have hnS : (interior S).Nonempty := hSC.mono inter_subset_right
  have hnA : (interior A).Nonempty := hAC.mono inter_subset_right
  have hnB : (interior B).Nonempty := hBC.mono inter_subset_right
  have hcC := hC.interior.isConnected hnC
  have hcS := hS.interior.isConnected hnS
  have hcA := hA.interior.isConnected hnA
  have hcB := hB.interior.isConnected hnB
  have hcCS := hcC.union hSC hcS
  have hcCSA : IsConnected ((interior C ∪ interior S) ∪ interior A) :=
    hcCS.union (hAC.mono (inter_subset_inter_left _ (subset_union_left))) hcA
  have hcO : IsConnected O := hcCSA.union
    (hBC.mono (inter_subset_inter_left _ (subset_union_left.trans subset_union_left))) hcB
  have hOS : O ⊆ interior (S ∪ A ∪ B ∪ C) := by
    apply union_subset
    · apply union_subset
      · apply union_subset
        · exact interior_mono (subset_union_right)
        · exact interior_mono (subset_union_left.trans (subset_union_left.trans subset_union_left))
      · exact interior_mono (subset_union_right.trans (subset_union_left.trans subset_union_left))
    · exact interior_mono (subset_union_right.trans subset_union_left)
  have hcover {T : Set Plane} (ht : Convex ℝ T) (hne : (interior T).Nonempty)
      (hsub : interior T ⊆ O) : T ⊆ closure O := by
    have heq := ht.closure_interior_eq_closure_of_nonempty_interior hne
    exact subset_closure.trans (heq ▸ closure_mono hsub)
  have hdense : S ∪ A ∪ B ∪ C ⊆ closure O := by
    apply union_subset
    · apply union_subset
      · apply union_subset
        · exact hcover hS hnS (subset_union_right.trans (subset_union_left.trans subset_union_left))
        · exact hcover hA hnA (subset_union_right.trans subset_union_left)
      · exact hcover hB hnB subset_union_right
    · exact hcover hC hnC (subset_union_left.trans (subset_union_left.trans subset_union_left))
  exact sharpnessOrderHull_isConnected_of_dense_interior hcO hOS hdense

private theorem convex_coord_rectangle (l₀ u₀ l₁ u₁ : ℝ) :
    Convex ℝ {x : Plane | l₀ ≤ x 0 ∧ x 0 ≤ u₀ ∧ l₁ ≤ x 1 ∧ x 1 ≤ u₁} := by
  exact (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap.isLinear l₀).inter
    ((convex_halfSpace_le (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap.isLinear u₀).inter
    ((convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toLinearMap.isLinear l₁).inter
      (convex_halfSpace_le (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toLinearMap.isLinear u₁)))

private theorem coord_rectangle_interior (l₀ u₀ l₁ u₁ : ℝ) {x : Plane}
    (hx : l₀ < x 0 ∧ x 0 < u₀ ∧ l₁ < x 1 ∧ x 1 < u₁) :
    x ∈ interior {y : Plane | l₀ ≤ y 0 ∧ y 0 ≤ u₀ ∧ l₁ ≤ y 1 ∧ y 1 ≤ u₁} := by
  have hcoord (i : Fin 2) : Continuous fun z : Plane => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
  let Q : Set Plane := {y | l₀ < y 0 ∧ y 0 < u₀ ∧ l₁ < y 1 ∧ y 1 < u₁}
  have hQ : IsOpen Q := (isOpen_lt continuous_const (hcoord 0)).inter
    ((isOpen_lt (hcoord 0) continuous_const).inter
    ((isOpen_lt continuous_const (hcoord 1)).inter (isOpen_lt (hcoord 1) continuous_const)))
  have hsub : Q ⊆ {y : Plane | l₀ ≤ y 0 ∧ y 0 ≤ u₀ ∧ l₁ ≤ y 1 ∧ y 1 ≤ u₁} := by
    intro y h
    exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  exact interior_maximal hsub hQ hx

private theorem convex_sharpnessStrip (D : ℝ) : Convex ℝ (sharpnessStrip D) := by
  have hsum := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)).toLinearMap.isLinear
  have h := ((convex_coord_rectangle (-3 * D) (3 * D) (-3 * D) (3 * D)).inter
    (convex_halfSpace_ge hsum (-(1 / 2 : ℝ)))).inter (convex_halfSpace_le hsum (1 / 2 : ℝ))
  convert h using 1
  ext x
  simp only [sharpnessStrip, mem_setOf_eq, mem_inter_iff, abs_le]
  tauto

private theorem sharpnessStrip_interior {D : ℝ} {x : Plane}
    (hx : -3 * D < x 0 ∧ x 0 < 3 * D ∧ -3 * D < x 1 ∧ x 1 < 3 * D ∧
      |x 0 + x 1| < 1 / 2) : x ∈ interior (sharpnessStrip D) := by
  have hrect := coord_rectangle_interior (-3 * D) (3 * D) (-3 * D) (3 * D)
    ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  have hc (i : Fin 2) : Continuous fun z : Plane => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
  have hopen : IsOpen {y : Plane | |y 0 + y 1| < 1 / 2} :=
    isOpen_lt ((hc 0).add (hc 1)).abs continuous_const
  have hsub : {y : Plane | |y 0 + y 1| < 1 / 2} ⊆
      {y : Plane | |y 0 + y 1| ≤ 1 / 2} := by
    intro y hy
    change |y 0 + y 1| ≤ 1 / 2
    exact le_of_lt hy
  have habs : x ∈ interior {y : Plane | |y 0 + y 1| ≤ 1 / 2} :=
    interior_maximal hsub hopen hx.2.2.2.2
  have hsub' : ({y : Plane | -3 * D ≤ y 0 ∧ y 0 ≤ 3 * D ∧
      -3 * D ≤ y 1 ∧ y 1 ≤ 3 * D} ∩ {y : Plane | |y 0 + y 1| ≤ 1 / 2}) ⊆
      sharpnessStrip D := by
    intro y hy
    exact ⟨hy.1.1, hy.1.2.1, hy.1.2.2.1, hy.1.2.2.2, hy.2⟩
  apply interior_mono hsub'
  rw [interior_inter]
  exact ⟨hrect, habs⟩

/-- The constant-density sharpness domain is connected. -/
theorem sharpnessOrderHull_source_isConnected {R D : ℝ}
    (hR : 2 < R) (hD : 8 * (R + 1) < D) :
    IsConnected (sharpnessOrderHull (sharpnessSource R D)) := by
  have hDpos : 0 < D := by linarith
  have hS : Convex ℝ (sharpnessCore R) := convex_coord_rectangle _ _ _ _
  have hA : Convex ℝ (sharpnessWallPlus D) := convex_coord_rectangle _ _ _ _
  have hB : Convex ℝ (sharpnessWallMinus D) := convex_coord_rectangle _ _ _ _
  have hSC : (interior (sharpnessStrip D) ∩ interior (sharpnessCore R)).Nonempty := by
    refine ⟨pt 0 0, ?_, ?_⟩
    · apply sharpnessStrip_interior
      simp only [pt_zero, pt_one, add_zero, abs_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩
    · apply coord_rectangle_interior
      simp only [pt_zero, pt_one]
      exact ⟨by linarith, by norm_num, by norm_num, by linarith⟩
  have hAC : (interior (sharpnessStrip D) ∩ interior (sharpnessWallPlus D)).Nonempty := by
    refine ⟨pt (-5 * D / 2) (5 * D / 2), ?_, ?_⟩
    · apply sharpnessStrip_interior
      simp only [pt_zero, pt_one]
      have heq : -5 * D / 2 + 5 * D / 2 = 0 := by ring
      rw [heq, abs_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩
    · apply coord_rectangle_interior
      simp only [pt_zero, pt_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hBC : (interior (sharpnessStrip D) ∩ interior (sharpnessWallMinus D)).Nonempty := by
    refine ⟨pt (5 * D / 2) (-5 * D / 2), ?_, ?_⟩
    · apply sharpnessStrip_interior
      simp only [pt_zero, pt_one]
      have heq : 5 * D / 2 + -5 * D / 2 = 0 := by ring
      rw [heq, abs_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩
    · apply coord_rectangle_interior
      simp only [pt_zero, pt_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact sharpnessOrderHull_connected_four_pieces hS hA hB (convex_sharpnessStrip D) hSC hAC hBC

/-- The ball used for the local scaling limit lies in the domain. -/
theorem sharpnessOrderHull_source_contains_ball {R D : ℝ} (hR : 2 < R) :
    Metric.ball (0 : Plane) (1 / 4 : ℝ) ⊆ sharpnessOrderHull (sharpnessSource R D) := by
  intro x hx
  have hxnorm : ‖x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have h0 : |x 0| < 1 / 4 := lt_of_le_of_lt (abs_coord_le_norm x 0) hxnorm
  have h1 : |x 1| < 1 / 4 := lt_of_le_of_lt (abs_coord_le_norm x 1) hxnorm
  have h0' := abs_lt.mp h0
  have h1' := abs_lt.mp h1
  apply sharpnessCore_in_orderHull
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- All normalized geometric domain hypotheses for the constant-density
counterexample. -/
theorem sharpnessOrderHull_source_domain (φ : PlanarNorm) (p : Plane)
    (hp : p ∈ φ.cornerSet) (hflat : φ.flatCone p = upperRightQuadrant)
    {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D) :
    IsOpen (sharpnessOrderHull (sharpnessSource R D)) ∧
    Bornology.IsBounded (sharpnessOrderHull (sharpnessSource R D)) ∧
    IsConnected (sharpnessOrderHull (sharpnessSource R D)) ∧
    ¬ Convex ℝ (sharpnessOrderHull (sharpnessSource R D)) ∧
    IsParetoEfficient φ (sharpnessOrderHull (sharpnessSource R D)) ∧
    IsCompatible φ (sharpnessOrderHull (sharpnessSource R D)) ∧
    Metric.ball (0 : Plane) (1 / 4 : ℝ) ⊆ sharpnessOrderHull (sharpnessSource R D) := by
  obtain ⟨ho, hb, he, hc⟩ := sharpnessOrderHull_domain φ p hp hflat _
    (sharpnessSource_isBounded hR hD)
  exact ⟨ho, hb, sharpnessOrderHull_source_isConnected hR hD,
    sharpnessOrderHull_not_convex hR hD, he, hc, sharpnessOrderHull_source_contains_ball hR⟩

end ParetoPeeling
