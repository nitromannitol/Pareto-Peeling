import ParetoPeeling.Steps.Corrected.SharpnessP1WallInterior

/-! # Large compatible square containing the core and walls -/

open Set

namespace ParetoPeeling

/-- The open coordinate square of half-side `B`. -/
def sharpnessP1_square (B : ℝ) : Set Plane :=
  {x | |x 0| < B ∧ |x 1| < B}

/-- The coordinate square is the order hull of its opposite vertices. -/
theorem sharpnessP1_square_eq_orderHull (B : ℝ) (hB : 0 ≤ B) :
    sharpnessP1_square B = sharpnessOrderHull {pt (-B) (-B), pt B B} := by
  ext x
  constructor
  · intro hx
    obtain ⟨h0, h1⟩ := hx
    obtain ⟨h0l, h0u⟩ := abs_lt.mp h0
    obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
    exact ⟨⟨pt (-B) (-B), by simp, by simpa using h0l, by simpa using h1l⟩,
      ⟨pt B B, by simp, by simpa using h0u, by simpa using h1u⟩⟩
  · rintro ⟨⟨a, ha, ha0, ha1⟩, ⟨b, hb, hb0, hb1⟩⟩
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [pt_zero, pt_one] at * <;>
      exact ⟨abs_lt.mpr (by constructor <;> linarith),
        abs_lt.mpr (by constructor <;> linarith)⟩

theorem sharpnessP1_square_isOpen (B : ℝ) (hB : 0 ≤ B) : IsOpen (sharpnessP1_square B) := by
  rw [sharpnessP1_square_eq_orderHull B hB]
  exact sharpnessOrderHull_isOpen _

theorem sharpnessP1_square_bounded (B : ℝ) (hB : 0 ≤ B) : Bornology.IsBounded (sharpnessP1_square B) := by
  rw [sharpnessP1_square_eq_orderHull B hB]
  exact sharpnessOrderHull_isBounded _ (Set.Finite.isBounded (by simp))

theorem sharpnessP1_square_convex (B : ℝ) : Convex ℝ (sharpnessP1_square B) := by
  intro x hx y hy a b ha hb hab
  have key : ∀ i : Fin 2, |x i| < B → |y i| < B → |(a • x + b • y) i| < B := fun i h1 h2 => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < B := by
        rcases ha.lt_or_eq with ha' | ha'
        · have hm := congrArg (fun t : ℝ => t * B) hab
          nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
        · subst ha'
          have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
  exact ⟨key 0 hx.1 hy.1, key 1 hx.2 hy.2⟩

/-- A square strictly larger than both core and walls satisfies the domain
inclusions required for the profile bounds. -/
theorem sharpnessP1_square_contains_sources {R D B : ℝ}
    (hR : 2 < R) (_hD : 0 < D) (hBR : R < B) (hBD : 3 * D < B) :
    sharpnessCore R ⊆ sharpnessP1_square B ∧
    sharpnessP1_wallOpenPlus D ⊆ sharpnessP1_square B ∧
    sharpnessP1_wallOpenMinus D ⊆ sharpnessP1_square B ∧
    sharpnessP1_square B ⊆ rect (pt (-B) (-B)) (pt B B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨h0, h1, h2, h3⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · intro x hx
    rcases hx with ⟨h0, h1, h2, h3⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · intro x hx
    rcases hx with ⟨h0, h1, h2, h3⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    obtain ⟨h0l, h0u⟩ := abs_lt.mp h0
    obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
    simpa only [rect, mem_setOf_eq, pt_zero, pt_one] using
      (show -B ≤ x 0 ∧ x 0 ≤ B ∧ -B ≤ x 1 ∧ x 1 ≤ B from
        ⟨h0l.le, h0u.le, h1l.le, h1u.le⟩)

end ParetoPeeling
