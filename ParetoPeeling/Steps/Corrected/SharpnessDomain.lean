import ParetoPeeling.Steps.Corrected.SharpnessOrderHull

/-! # Source geometry for the constant-density sharpness domain -/

open Set

namespace ParetoPeeling

/-- The central rectangle in the constant-density construction. -/
def sharpnessCore (R : ℝ) : Set Plane :=
  {x | -R ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ R}

/-- The northwest wall. -/
def sharpnessWallPlus (D : ℝ) : Set Plane :=
  {x | -3 * D ≤ x 0 ∧ x 0 ≤ -2 * D ∧ 2 * D ≤ x 1 ∧ x 1 ≤ 3 * D}

/-- The southeast wall. -/
def sharpnessWallMinus (D : ℝ) : Set Plane :=
  {x | 2 * D ≤ x 0 ∧ x 0 ≤ 3 * D ∧ -3 * D ≤ x 1 ∧ x 1 ≤ -2 * D}

/-- The diagonal strip joining the walls to the central rectangle. -/
def sharpnessStrip (D : ℝ) : Set Plane :=
  {x | -3 * D ≤ x 0 ∧ x 0 ≤ 3 * D ∧ -3 * D ≤ x 1 ∧ x 1 ≤ 3 * D ∧
    |x 0 + x 1| ≤ 1 / 2}

/-- The source set for the order-hull domain. -/
def sharpnessSource (R D : ℝ) : Set Plane :=
  sharpnessCore R ∪ sharpnessWallPlus D ∪ sharpnessWallMinus D ∪ sharpnessStrip D

/-- The interior of the central rectangle belongs to the order hull. -/
theorem sharpnessCore_in_orderHull {R D : ℝ} {x : Plane}
    (hx : -R < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < R) :
    x ∈ sharpnessOrderHull (sharpnessSource R D) := by
  refine ⟨⟨pt ((-R + x 0) / 2) ((-1 + x 1) / 2), ?_, ?_, ?_⟩,
    ⟨pt ((x 0 + 1) / 2) ((x 1 + R) / 2), ?_, ?_, ?_⟩⟩
  all_goals simp only [sharpnessSource, sharpnessCore, mem_union, mem_setOf_eq,
    pt_zero, pt_one]
  all_goals rcases hx with ⟨h0, h1, h2, h3⟩
  all_goals first | (left; left; left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩) | linarith

/-- The source set is bounded under the separation assumptions. -/
theorem sharpnessSource_isBounded {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D) :
    Bornology.IsBounded (sharpnessSource R D) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨6 * D, ?_⟩
  intro x hx
  have hc : |x 0| ≤ 3 * D ∧ |x 1| ≤ 3 * D := by
    simp only [sharpnessSource, sharpnessCore, sharpnessWallPlus, sharpnessWallMinus,
      sharpnessStrip, mem_union, mem_setOf_eq] at hx
    rcases hx with (((h | h) | h) | h) <;>
      rcases h with ⟨h0, h1, h2, h3⟩ <;>
      constructor <;> apply abs_le.mpr <;> constructor <;> linarith [h3]
  calc
    ‖x‖ ≤ |x 0| + |x 1| := norm_le_abs_coord_add_abs_coord x
    _ ≤ 6 * D := by linarith [hc.1, hc.2]

/-- Near the origin, the northeast section of the order hull is a rectangle. -/
theorem sharpnessOrderHull_local_ne {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D)
    {x y : Plane} (hx0 : |x 0| < 1 / 3) (hx1 : |x 1| < 1 / 3) :
    (y ∈ sharpnessOrderHull (sharpnessSource R D) ∧ x 0 < y 0 ∧ x 1 < y 1) ↔
      (x 0 < y 0 ∧ y 0 < 1 ∧ x 1 < y 1 ∧ y 1 < R) := by
  have hx0' := abs_lt.mp hx0
  have hx1' := abs_lt.mp hx1
  constructor
  · rintro ⟨⟨_, ⟨z, hz, hz0, hz1⟩⟩, hy0, hy1⟩
    have hb : z 0 ≤ 1 ∧ z 1 ≤ R := by
      simp only [sharpnessSource, sharpnessCore, sharpnessWallPlus, sharpnessWallMinus,
        sharpnessStrip, mem_union, mem_setOf_eq] at hz
      rcases hz with (((h | h) | h) | h)
      · exact ⟨h.2.1, h.2.2.2⟩
      · rcases h with ⟨h0, h1, h2, h3⟩; constructor <;> linarith
      · rcases h with ⟨h0, h1, h2, h3⟩; constructor <;> linarith
      · rcases h with ⟨h0, h1, h2, h3, hsum⟩
        have hs := (abs_le.mp hsum).2
        constructor <;> linarith
    exact ⟨hy0, lt_of_lt_of_le hz0 hb.1, hy1, lt_of_lt_of_le hz1 hb.2⟩
  · rintro ⟨hy0, hy0', hy1, hy1'⟩
    refine ⟨sharpnessCore_in_orderHull ?_, hy0, hy1⟩
    exact ⟨by linarith, hy0', by linarith, hy1'⟩

/-- Near the origin, the southwest section of the order hull is a rectangle. -/
theorem sharpnessOrderHull_local_sw {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D)
    {x y : Plane} (hx0 : |x 0| < 1 / 3) (hx1 : |x 1| < 1 / 3) :
    (y ∈ sharpnessOrderHull (sharpnessSource R D) ∧ y 0 < x 0 ∧ y 1 < x 1) ↔
      (-R < y 0 ∧ y 0 < x 0 ∧ -1 < y 1 ∧ y 1 < x 1) := by
  have hx0' := abs_lt.mp hx0
  have hx1' := abs_lt.mp hx1
  constructor
  · rintro ⟨⟨⟨z, hz, hz0, hz1⟩, _⟩, hy0, hy1⟩
    have hb : -R ≤ z 0 ∧ -1 ≤ z 1 := by
      simp only [sharpnessSource, sharpnessCore, sharpnessWallPlus, sharpnessWallMinus,
        sharpnessStrip, mem_union, mem_setOf_eq] at hz
      rcases hz with (((h | h) | h) | h)
      · exact ⟨h.1, h.2.2.1⟩
      · rcases h with ⟨h0, h1, h2, h3⟩; constructor <;> linarith
      · rcases h with ⟨h0, h1, h2, h3⟩; constructor <;> linarith
      · rcases h with ⟨h0, h1, h2, h3, hsum⟩
        have hs := (abs_le.mp hsum).1
        constructor <;> linarith
    exact ⟨lt_of_le_of_lt hb.1 hz0, hy0, lt_of_le_of_lt hb.2 hz1, hy1⟩
  · rintro ⟨hy0, hy0', hy1, hy1'⟩
    refine ⟨sharpnessCore_in_orderHull ?_, hy0', hy1'⟩
    exact ⟨hy0, by linarith, hy1, by linarith⟩

/-- The wall and the central rectangle give a midpoint outside the domain. -/
theorem sharpnessOrderHull_not_convex {R D : ℝ} (hR : 2 < R)
    (hD : 8 * (R + 1) < D) :
    ¬ Convex ℝ (sharpnessOrderHull (sharpnessSource R D)) := by
  let a : Plane := pt (-5 * D / 2) (5 * D / 2)
  let b : Plane := pt 0 (R - 1)
  let m : Plane := pt (-5 * D / 4) (5 * D / 4 + (R - 1) / 2)
  have ha : a ∈ sharpnessOrderHull (sharpnessSource R D) := by
    refine ⟨⟨pt (-5 * D / 2 - 1) (5 * D / 2 - 1), ?_, ?_, ?_⟩,
      ⟨pt (-5 * D / 2 + 1) (5 * D / 2 + 1), ?_, ?_, ?_⟩⟩
    all_goals simp only [a, sharpnessSource, sharpnessWallPlus, mem_union, mem_setOf_eq,
      pt_zero, pt_one]
    all_goals first | (left; left; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩) | linarith
  have hb : b ∈ sharpnessOrderHull (sharpnessSource R D) := by
    apply sharpnessCore_in_orderHull
    simp only [b, pt_zero, pt_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hm : m ∉ sharpnessOrderHull (sharpnessSource R D) := by
    rintro ⟨_, ⟨z, hz, hz0, hz1⟩⟩
    simp only [m, pt_zero, pt_one] at hz0 hz1
    simp only [sharpnessSource, sharpnessCore, sharpnessWallPlus, sharpnessWallMinus,
      sharpnessStrip, mem_union, mem_setOf_eq] at hz
    rcases hz with (((h | h) | h) | h)
    · rcases h with ⟨h0, h1, h2, h3⟩; linarith
    · rcases h with ⟨h0, h1, h2, h3⟩; linarith
    · rcases h with ⟨h0, h1, h2, h3⟩; linarith
    · rcases h with ⟨h0, h1, h2, h3, hsum⟩
      have hs := (abs_le.mp hsum).2
      linarith
  intro hconv
  apply hm
  have hmid := hconv.midpoint_mem ha hb
  have heq : midpoint ℝ a b = m := by
    rw [midpoint_eq_smul_add]
    ext i
    fin_cases i <;> simp [a, b, m, PiLp.smul_apply, PiLp.add_apply] <;> ring
  rwa [heq] at hmid

end ParetoPeeling
