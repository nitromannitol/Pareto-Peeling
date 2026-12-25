import ParetoPeeling.Steps.Sec7.Prop74

/-! # Steps of the proof of Lemma 7.9 (`lemma:convex-thing`)

Lemma 7.9: if `q ∈ ℝ² \ {0}` and
`y^{+,+} ∈ int Q_{+,+}(q)`, `y^{-,+} ∈ int Q_{-,+}(q)`, `y^{+,-} ∈ int Q_{+,-}(q)`,
`y^{-,-} ∈ int Q_{-,-}(q)`, then `0 ∈ int conv(y^{+,+}, y^{-,+}, y^{+,-}, y^{-,-})`.

The printed proof derives the lemma from Theorem 2.1 (`thm:cone_efficient`, a cited
result of Durier-Michelot) and Corollary 2.1 applied to the auxiliary norm
`φ_q(q') = |⟨q', q⟩| + |⟨q', q^⊥⟩|`. To keep `lemma79` free of that literature input, the formal proof
is a direct elementary argument in the frame `{q, q^⊥}`:

* membership in `int Q_•(q)` forces both coordinates `⟨y^•, q⟩`, `⟨y^•, q^⊥⟩` to be strictly of the
  prescribed sign (`Lemma79InteriorQuadrantStep`), which is an open condition on `0`;
* if `z` is a point such that the four vectors `y^• - z` have the four strict sign patterns, then `z`
  lies in the convex hull: two segment crossings of the line `⟨· - z, q⟩ = 0` (between the `+`/`-`
  columns) give points `a, b`, and one crossing of `⟨· - z, q^⊥⟩ = 0` between `b` and `a` gives `z`
  (`Lemma79HullStep`);
* the set of such `z` is open and contains `0`, hence `0` is an interior point of the hull.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- If a set `s` lies in the closed half-plane `{x | 0 ≤ ⟨x, u⟩}` with `u ≠ 0`, then every interior
point `y` of `s` satisfies `0 < ⟨y, u⟩` (moving from `y` by a small multiple of `-u` stays in `s`). -/
lemma pos_of_mem_interior {s : Set Plane} {u y : Plane} (hu : u ≠ 0)
    (hs : ∀ x ∈ s, 0 ≤ ⟪x, u⟫_ℝ) (hy : y ∈ interior s) : 0 < ⟪y, u⟫_ℝ := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨ε, hε, hball⟩ := hy
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have htpos : 0 < ε / (2 * ‖u‖) := by positivity
  have hmem : y - (ε / (2 * ‖u‖)) • u ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg htpos.le]
    field_simp
    linarith
  have h := hs _ (hball hmem)
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have : 0 < ε / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
  linarith

/-- **Interior of the four quadrants** (used in the proof of Lemma 7.9):
a point `y` in the interior of `Q_{±,±}(q)` has both
coordinates `⟨y, q⟩`, `⟨y, q^⊥⟩` strictly of the sign defining the quadrant. -/
def Lemma79InteriorQuadrantStep : Prop :=
  ∀ q : Plane, q ≠ 0 →
    (∀ y ∈ interior (quadrantPlusPlus q), 0 < ⟪y, q⟫_ℝ ∧ 0 < ⟪y, perp q⟫_ℝ) ∧
    (∀ y ∈ interior (quadrantMinusPlus q), ⟪y, q⟫_ℝ < 0 ∧ 0 < ⟪y, perp q⟫_ℝ) ∧
    (∀ y ∈ interior (quadrantPlusMinus q), 0 < ⟪y, q⟫_ℝ ∧ ⟪y, perp q⟫_ℝ < 0) ∧
    (∀ y ∈ interior (quadrantMinusMinus q), ⟪y, q⟫_ℝ < 0 ∧ ⟪y, perp q⟫_ℝ < 0)

/-- Proof of `Lemma79InteriorQuadrantStep`: apply `pos_of_mem_interior` with `u ∈ {q, -q, q^⊥, -q^⊥}`. -/
theorem lemma79InteriorQuadrantStep : Lemma79InteriorQuadrantStep := by
  intro q hq
  have hp := perp_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.2 hq
  have hnp : -perp q ≠ 0 := neg_ne_zero.2 hp
  refine ⟨fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · exact pos_of_mem_interior hq (fun x hx => hx.1) hy
  · exact pos_of_mem_interior hp (fun x hx => hx.2) hy
  · have := pos_of_mem_interior hnq (fun x hx => by rw [inner_neg_right]; linarith [hx.1]) hy
    rw [inner_neg_right] at this
    linarith
  · exact pos_of_mem_interior hp (fun x hx => hx.2) hy
  · exact pos_of_mem_interior hq (fun x hx => hx.1) hy
  · have := pos_of_mem_interior hnp (fun x hx => by rw [inner_neg_right]; linarith [hx.2]) hy
    rw [inner_neg_right] at this
    linarith
  · have := pos_of_mem_interior hnq (fun x hx => by rw [inner_neg_right]; linarith [hx.1]) hy
    rw [inner_neg_right] at this
    linarith
  · have := pos_of_mem_interior hnp (fun x hx => by rw [inner_neg_right]; linarith [hx.2]) hy
    rw [inner_neg_right] at this
    linarith

/-- For `s + t = 1`, the point `s • x + t • y` minus `z` is the same combination of `x - z` and `y - z`. -/
lemma smul_add_sub_eq {x y z : Plane} {s t : ℝ} (h : s + t = 1) :
    (s • x + t • y) - z = s • (x - z) + t • (y - z) := by
  have ht : t = 1 - s := by linarith
  subst ht
  module

/-- Inner products of `(s • x + t • y) - z` for `s + t = 1` are the corresponding convex combinations. -/
lemma inner_smul_add_sub {x y z w : Plane} {s t : ℝ} (h : s + t = 1) :
    ⟪(s • x + t • y) - z, w⟫_ℝ = s * ⟪x - z, w⟫_ℝ + t * ⟪y - z, w⟫_ℝ := by
  rw [smul_add_sub_eq h, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- If `x - z` and `y - z` lie strictly on opposite sides of the line `u^⊥` (in the sense
`⟨x - z, u⟩ < 0 < ⟨y - z, u⟩`), a strict convex combination `s • x + t • y` satisfies
`⟨(s • x + t • y) - z, u⟩ = 0`. -/
lemma exists_segment_inner_eq_zero {x y z u : Plane} (hx : ⟪x - z, u⟫_ℝ < 0)
    (hy : 0 < ⟪y - z, u⟫_ℝ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ ⟪(s • x + t • y) - z, u⟫_ℝ = 0 := by
  have hD : 0 < ⟪y - z, u⟫_ℝ - ⟪x - z, u⟫_ℝ := by linarith
  have hst : ⟪y - z, u⟫_ℝ / (⟪y - z, u⟫_ℝ - ⟪x - z, u⟫_ℝ) +
      -⟪x - z, u⟫_ℝ / (⟪y - z, u⟫_ℝ - ⟪x - z, u⟫_ℝ) = 1 := by
    field_simp
    ring
  refine ⟨⟪y - z, u⟫_ℝ / (⟪y - z, u⟫_ℝ - ⟪x - z, u⟫_ℝ),
    -⟪x - z, u⟫_ℝ / (⟪y - z, u⟫_ℝ - ⟪x - z, u⟫_ℝ), div_pos hy hD, div_pos (neg_pos.2 hx) hD, hst, ?_⟩
  rw [inner_smul_add_sub hst]
  field_simp
  ring

/-- **Hull step** (used in the proof of Lemma 7.9): if the
vectors `y^• - z` have the four strict sign patterns of the quadrants `Q_•(q)` in the frame `{q, q^⊥}`,
then `z ∈ conv(y^{+,+}, y^{-,+}, y^{+,-}, y^{-,-})`. -/
def Lemma79HullStep : Prop :=
  ∀ q : Plane, q ≠ 0 → ∀ yPP yMP yPM yMM z : Plane,
    (0 < ⟪yPP - z, q⟫_ℝ ∧ 0 < ⟪yPP - z, perp q⟫_ℝ) →
    (⟪yMP - z, q⟫_ℝ < 0 ∧ 0 < ⟪yMP - z, perp q⟫_ℝ) →
    (0 < ⟪yPM - z, q⟫_ℝ ∧ ⟪yPM - z, perp q⟫_ℝ < 0) →
    (⟪yMM - z, q⟫_ℝ < 0 ∧ ⟪yMM - z, perp q⟫_ℝ < 0) →
      z ∈ convexHull ℝ {yPP, yMP, yPM, yMM}

/-- Proof of `Lemma79HullStep`: two crossings of `{⟨· - z, q⟩ = 0}` give `a ∈ [yMP, yPP]` and
`b ∈ [yMM, yPM]` with `⟨a - z, q^⊥⟩ > 0 > ⟨b - z, q^⊥⟩`, then a crossing of `{⟨· - z, q^⊥⟩ = 0}` on
`[b, a]` gives a point `c` with `c - z` orthogonal to both `q` and `q^⊥`, i.e. `c = z`. -/
theorem lemma79HullStep : Lemma79HullStep := by
  intro q hq yPP yMP yPM yMM z hPP hMP hPM hMM
  set S : Set Plane := {yPP, yMP, yPM, yMM} with hS
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hPPm : yPP ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [hS])
  have hMPm : yMP ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [hS])
  have hPMm : yPM ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [hS])
  have hMMm : yMM ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [hS])
  obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, ha⟩ := exists_segment_inner_eq_zero hMP.1 hPP.1
  obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, hb⟩ := exists_segment_inner_eq_zero hMM.1 hPM.1
  have ham : s₁ • yMP + t₁ • yPP ∈ convexHull ℝ S := hconv hMPm hPPm hs₁.le ht₁.le hst₁
  have hbm : s₂ • yMM + t₂ • yPM ∈ convexHull ℝ S := hconv hMMm hPMm hs₂.le ht₂.le hst₂
  have ha' : 0 < ⟪(s₁ • yMP + t₁ • yPP) - z, perp q⟫_ℝ := by
    rw [inner_smul_add_sub hst₁]
    have := mul_pos hs₁ hMP.2
    have := mul_pos ht₁ hPP.2
    linarith
  have hb' : ⟪(s₂ • yMM + t₂ • yPM) - z, perp q⟫_ℝ < 0 := by
    rw [inner_smul_add_sub hst₂]
    have := mul_neg_of_pos_of_neg hs₂ hMM.2
    have := mul_neg_of_pos_of_neg ht₂ hPM.2
    linarith
  obtain ⟨s₃, t₃, hs₃, ht₃, hst₃, hc⟩ := exists_segment_inner_eq_zero hb' ha'
  have hcm : s₃ • (s₂ • yMM + t₂ • yPM) + t₃ • (s₁ • yMP + t₁ • yPP) ∈ convexHull ℝ S :=
    hconv hbm ham hs₃.le ht₃.le hst₃
  have hcq : ⟪(s₃ • (s₂ • yMM + t₂ • yPM) + t₃ • (s₁ • yMP + t₁ • yPP)) - z, q⟫_ℝ = 0 := by
    rw [inner_smul_add_sub hst₃, hb, ha]
    ring
  have hcz : (s₃ • (s₂ • yMM + t₂ • yPM) + t₃ • (s₁ • yMP + t₁ • yPP)) - z = 0 :=
    eq_of_inner_eq_of_inner_perp_eq hq (by rw [hcq, inner_zero_left])
      (by rw [hc, inner_zero_left])
  rwa [sub_eq_zero.1 hcz] at hcm

/-- **Lemma 7.9** (`lemma:convex-thing`), assembled from `Lemma79InteriorQuadrantStep` and
`Lemma79HullStep`: the set of `z` for which the eight strict sign conditions on `y^• - z` hold is open,
contains `0`, and is contained in the convex hull. -/
theorem lemma79_of_steps (hI : Lemma79InteriorQuadrantStep) (hH : Lemma79HullStep) :
    Lemma79ConvexThingStmt := by
  intro q hq yPP yMP yPM yMM hPP hMP hPM hMM
  obtain ⟨hI1, hI2, hI3, hI4⟩ := hI q hq
  have hc : ∀ y w : Plane, Continuous fun z : Plane => ⟪y - z, w⟫_ℝ := fun y w => by fun_prop
  set U : Set Plane :=
    {z | (0 < ⟪yPP - z, q⟫_ℝ ∧ 0 < ⟪yPP - z, perp q⟫_ℝ) ∧
      (⟪yMP - z, q⟫_ℝ < 0 ∧ 0 < ⟪yMP - z, perp q⟫_ℝ) ∧
      (0 < ⟪yPM - z, q⟫_ℝ ∧ ⟪yPM - z, perp q⟫_ℝ < 0) ∧
      (⟪yMM - z, q⟫_ℝ < 0 ∧ ⟪yMM - z, perp q⟫_ℝ < 0)} with hU
  have hUopen : IsOpen U := by
    refine IsOpen.and (IsOpen.and (isOpen_lt continuous_const (hc _ _))
      (isOpen_lt continuous_const (hc _ _))) (IsOpen.and (IsOpen.and
      (isOpen_lt (hc _ _) continuous_const) (isOpen_lt continuous_const (hc _ _))) (IsOpen.and
      (IsOpen.and (isOpen_lt continuous_const (hc _ _)) (isOpen_lt (hc _ _) continuous_const))
      (IsOpen.and (isOpen_lt (hc _ _) continuous_const) (isOpen_lt (hc _ _) continuous_const))))
  have h0 : (0 : Plane) ∈ U := by
    simp only [hU, Set.mem_setOf_eq, sub_zero]
    exact ⟨hI1 yPP hPP, hI2 yMP hMP, hI3 yPM hPM, hI4 yMM hMM⟩
  have hsub : U ⊆ convexHull ℝ {yPP, yMP, yPM, yMM} := fun z hz =>
    hH q hq yPP yMP yPM yMM z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hUopen.mem_nhds h0) hsub)

/-- **Lemma 7.9** (`lemma:convex-thing`). -/
theorem lemma79ConvexThing : Lemma79ConvexThingStmt :=
  lemma79_of_steps lemma79InteriorQuadrantStep lemma79HullStep

end ParetoPeeling
