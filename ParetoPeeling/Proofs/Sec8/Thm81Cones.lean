import ParetoPeeling.Steps.Sec8.Thm81

/-! Fixed normalized cones inside the strict coordinate cones for the ℓ∞ norm. -/

namespace ParetoPeeling.Thm81

/-- The positive first normalized cone lies in the strict first coordinate cone. -/
theorem first_coordinate_cone {δ s v w a b : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hv : 2 * |w| < v)
    (hd : a - b = δ * s) (ha : a + b = v) :
    0 < a ∧ |b| < a ∧ |w| < a := by
  have hds : 0 < δ * s := mul_pos hδ hs
  have hw : 0 ≤ |w| := abs_nonneg w
  have hbw : -a < b ∧ b < a := ⟨by linarith, by linarith⟩
  refine ⟨by linarith, abs_lt.mpr hbw, ?_⟩
  linarith

/-- The positive second normalized cone lies in the strict second coordinate cone. -/
theorem second_coordinate_cone {δ s v w a b : ℝ}
    (hδ : 0 < δ) (hs : s < 0) (hv : 2 * |w| < v)
    (hd : a - b = δ * s) (ha : a + b = v) :
    0 < b ∧ |a| < b ∧ |w| < b := by
  apply first_coordinate_cone (s := -s) hδ (by linarith) hv <;> linarith

/-- The positive third normalized cone lies in the strict third coordinate cone. -/
theorem third_coordinate_cone {δ s v w a b : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : |s| + |v| < 2 * w)
    (hd : a - b = δ * s) (ha : a + b = v) :
    0 < w ∧ |a| < w ∧ |b| < w := by
  have hds : |δ * s| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg hδ]
    nlinarith [abs_nonneg s, mul_nonneg (sub_nonneg.mpr hδ1) (abs_nonneg s)]
  have hds' := abs_le.mp hds
  have hv₁ := le_abs_self v
  have hv₂ := neg_le_abs v
  have hs₀ := abs_nonneg s
  have hv₀ := abs_nonneg v
  refine ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- First-coordinate cone membership for a vector in the original coordinates. -/
theorem first_strictCoordinateCone {δ s v : ℝ} {x : Space3}
    (hδ : 0 < δ) (hs : 0 < s) (hv : 2 * |x 2| < v)
    (hd : x 0 - x 1 = δ * s) (ha : x 0 + x 1 = v) :
    0 < x 0 ∧ ∀ j : Fin 3, j ≠ 0 → |x j| < x 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := first_coordinate_cone hδ hs hv hd ha
  refine ⟨h₀, ?_⟩
  intro j hj
  fin_cases j <;> simp_all

/-- Second-coordinate cone membership for a vector in the original coordinates. -/
theorem second_strictCoordinateCone {δ s v : ℝ} {x : Space3}
    (hδ : 0 < δ) (hs : s < 0) (hv : 2 * |x 2| < v)
    (hd : x 0 - x 1 = δ * s) (ha : x 0 + x 1 = v) :
    0 < x 1 ∧ ∀ j : Fin 3, j ≠ 1 → |x j| < x 1 := by
  obtain ⟨h₁, h₀, h₂⟩ := second_coordinate_cone hδ hs hv hd ha
  refine ⟨h₁, ?_⟩
  intro j hj
  fin_cases j <;> simp_all

/-- Third-coordinate cone membership for a vector in the original coordinates. -/
theorem third_strictCoordinateCone {δ s v : ℝ} {x : Space3}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : |s| + |v| < 2 * x 2)
    (hd : x 0 - x 1 = δ * s) (ha : x 0 + x 1 = v) :
    0 < x 2 ∧ ∀ j : Fin 3, j ≠ 2 → |x j| < x 2 := by
  obtain ⟨h₂, h₀, h₁⟩ := third_coordinate_cone hδ hδ1 hw hd ha
  refine ⟨h₂, ?_⟩
  intro j hj
  fin_cases j <;> simp_all

/-- Reflection sends a strict positive coordinate cone to its negative counterpart. -/
theorem negative_strictCoordinateCone {d : ℕ} (x : HigherDim.Space d) (i : Fin d)
    (h : 0 < (-x) i ∧ ∀ j, j ≠ i → |(-x) j| < (-x) i) :
    0 < -x i ∧ ∀ j, j ≠ i → |x j| < -x i := by
  simpa only [PiLp.neg_apply, abs_neg] using h

/-- An error bound controls the change of an absolute value. -/
theorem abs_le_abs_add_error {x y ε : ℝ} (h : |x - y| ≤ ε) :
    |x| ≤ |y| + ε := by
  calc
    |x| = |(x - y) + y| := by rw [sub_add_cancel]
    _ ≤ |x - y| + |y| := abs_add_le _ _
    _ ≤ |y| + ε := by linarith

/-- A positive first normalized cone margin survives coordinate perturbations. -/
theorem first_normalized_cone_of_perturbation {m ε s v w s' v' w' : ℝ}
    (hm : 3 * ε < m) (hs : m ≤ s) (hv : m ≤ v - 2 * |w|)
    (hse : |s' - s| ≤ ε) (hve : |v' - v| ≤ ε) (hwe : |w' - w| ≤ ε) :
    0 < s' ∧ 2 * |w'| < v' := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hse
  have hs' := abs_le.mp hse
  have hv' := abs_le.mp hve
  have hw' := abs_le_abs_add_error hwe
  constructor <;> linarith

/-- A positive second normalized cone margin survives coordinate perturbations. -/
theorem second_normalized_cone_of_perturbation {m ε s v w s' v' w' : ℝ}
    (hm : 3 * ε < m) (hs : m ≤ -s) (hv : m ≤ v - 2 * |w|)
    (hse : |s' - s| ≤ ε) (hve : |v' - v| ≤ ε) (hwe : |w' - w| ≤ ε) :
    s' < 0 ∧ 2 * |w'| < v' := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hse
  have hs' := abs_le.mp hse
  have hv' := abs_le.mp hve
  have hw' := abs_le_abs_add_error hwe
  constructor <;> linarith

/-- A positive third normalized cone margin survives coordinate perturbations. -/
theorem third_normalized_cone_of_perturbation {m ε s v w s' v' w' : ℝ}
    (hm : 4 * ε < m) (hw : m ≤ 2 * w - |s| - |v|)
    (hse : |s' - s| ≤ ε) (hve : |v' - v| ≤ ε) (hwe : |w' - w| ≤ ε) :
    |s'| + |v'| < 2 * w' := by
  have hs' := abs_le_abs_add_error hse
  have hv' := abs_le_abs_add_error hve
  have hw' := abs_le.mp hwe
  linarith

/-- Boxes around the first outer witness retain its strict normalized cone. -/
theorem first_prism_witness_of_perturbation {r R s v w ε S V W : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hs : |s| ≤ 1) (hvw : |v| + 2 * |w| ≤ 2)
    (hε : 3 * ε < R - r)
    (hS : |S - (R - r * s)| ≤ ε)
    (hV : |V - (2 * R - r * v)| ≤ ε)
    (hW : |W - (-(r * w))| ≤ ε) :
    0 < S ∧ 2 * |W| < V := by
  obtain ⟨h₁, _, h₃, _⟩ := diamond_prism_witness_margins hr hR hs hvw
  apply first_normalized_cone_of_perturbation hε h₁ ?_ hS hV hW
  rw [abs_neg]
  linarith

/-- Boxes around the second outer witness retain its strict normalized cone. -/
theorem second_prism_witness_of_perturbation {r R s v w ε S V W : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hs : |s| ≤ 1) (hvw : |v| + 2 * |w| ≤ 2)
    (hε : 3 * ε < R - r)
    (hS : |S - (-R - r * s)| ≤ ε)
    (hV : |V - (2 * R - r * v)| ≤ ε)
    (hW : |W - (-(r * w))| ≤ ε) :
    S < 0 ∧ 2 * |W| < V := by
  obtain ⟨_, h₂, h₃, _⟩ := diamond_prism_witness_margins hr hR hs hvw
  apply second_normalized_cone_of_perturbation hε ?_ ?_ hS hV hW
  · linarith
  · rw [abs_neg]
    linarith

/-- Boxes around the third outer witness retain its strict normalized cone. -/
theorem third_prism_witness_of_perturbation {r R s v w ε S V W : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hs : |s| ≤ 1) (hvw : |v| + 2 * |w| ≤ 2)
    (hε : 4 * ε < R - r)
    (hS : |S - ((R - r) * s)| ≤ ε)
    (hV : |V - (-(r * v))| ≤ ε)
    (hW : |W - (R - r * w)| ≤ ε) :
    |S| + |V| < 2 * W := by
  obtain ⟨_, _, _, h₄⟩ := diamond_prism_witness_margins hr hR hs hvw
  apply third_normalized_cone_of_perturbation hε ?_ hS hV hW
  simpa only [abs_neg] using h₄

end ParetoPeeling.Thm81
