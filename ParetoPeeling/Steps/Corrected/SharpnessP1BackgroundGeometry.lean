import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothDensity

/-! # Background density on the two ordered sides of the core -/

namespace ParetoPeeling

/-- Southwest of the query region, the density is the background value
outside the enlarged core. -/
theorem sharpnessP1_density_eq_background_southwest {ε η R D : ℝ} {x : Plane}
    (hε : 0 < ε) (hε1 : ε < 1) (hD : 2 < D)
    (hx0 : x 0 < 1) (hx1 : x 1 < 1)
    (hout : x 0 ≤ -R - ε ∨ x 1 ≤ -1 - ε) :
    sharpnessP1_smoothDensity ε η R D x = η := by
  apply sharpnessP1_smoothDensity_eq_background
  · apply sharpnessP1_rectangleCutoff_eq_zero hε
    rcases hout with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · apply sharpnessP1_rectangleCutoff_eq_zero hε
    exact Or.inr (Or.inr (Or.inl (by linarith)))
  · apply sharpnessP1_rectangleCutoff_eq_zero hε
    exact Or.inl (by linarith)

/-- Northeast of the query region, the density is the background value
outside the enlarged core. -/
theorem sharpnessP1_density_eq_background_northeast {ε η R D : ℝ} {x : Plane}
    (hε : 0 < ε) (hε1 : ε < 1) (hD : 2 < D)
    (hx0 : -1 < x 0) (hx1 : -1 < x 1)
    (hout : 1 + ε ≤ x 0 ∨ R + ε ≤ x 1) :
    sharpnessP1_smoothDensity ε η R D x = η := by
  apply sharpnessP1_smoothDensity_eq_background
  · apply sharpnessP1_rectangleCutoff_eq_zero hε
    rcases hout with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · apply sharpnessP1_rectangleCutoff_eq_zero hε
    exact Or.inr (Or.inl (by linarith))
  · apply sharpnessP1_rectangleCutoff_eq_zero hε
    exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- A southwest chain is covered by the core, the background, and two thin
strips along the lower sides of the core. -/
theorem sharpnessP1_southwest_cover (ε R : ℝ) (hR : 2 < R) (q : Plane)
    (hq0 : q 0 < 1) (hq1 : q 1 < 1) :
    {z : Plane | z 0 < q 0 ∧ z 1 < q 1} ⊆
      sharpnessCore R ∪ {z : Plane | z 0 ≤ -R - ε ∨ z 1 ≤ -1 - ε} ∪
      {z : Plane | -R - ε ≤ z 0 ∧ z 0 ≤ -R ∧ -1 - ε ≤ z 1 ∧ z 1 ≤ 1} ∪
      {z : Plane | -R - ε ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 - ε ≤ z 1 ∧ z 1 ≤ -1} := by
  intro z hz
  by_cases hb : z 0 ≤ -R - ε ∨ z 1 ≤ -1 - ε
  · exact Or.inl (Or.inl (Or.inr hb))
  · push Not at hb
    by_cases h0 : z 0 < -R
    · exact Or.inl (Or.inr ⟨hb.1.le, h0.le, hb.2.le, (hz.2.trans hq1).le⟩)
    · by_cases h1 : z 1 < -1
      · exact Or.inr ⟨hb.1.le, (hz.1.trans hq0).le, hb.2.le, h1.le⟩
      · exact Or.inl (Or.inl (Or.inl ⟨le_of_not_gt h0, (hz.1.trans hq0).le,
          le_of_not_gt h1, by linarith [hz.2]⟩))

/-- A northeast chain is covered by the core, the background, and two thin
strips along the upper sides of the core. -/
theorem sharpnessP1_northeast_cover (ε R : ℝ) (hR : 2 < R) (q : Plane)
    (hq0 : -1 < q 0) (hq1 : -1 < q 1) :
    {z : Plane | q 0 < z 0 ∧ q 1 < z 1} ⊆
      sharpnessCore R ∪ {z : Plane | 1 + ε ≤ z 0 ∨ R + ε ≤ z 1} ∪
      {z : Plane | 1 ≤ z 0 ∧ z 0 ≤ 1 + ε ∧ -1 ≤ z 1 ∧ z 1 ≤ R + ε} ∪
      {z : Plane | -1 ≤ z 0 ∧ z 0 ≤ 1 + ε ∧ R ≤ z 1 ∧ z 1 ≤ R + ε} := by
  intro z hz
  by_cases hb : 1 + ε ≤ z 0 ∨ R + ε ≤ z 1
  · exact Or.inl (Or.inl (Or.inr hb))
  · push Not at hb
    by_cases h0 : 1 < z 0
    · exact Or.inl (Or.inr ⟨h0.le, hb.1.le, (hq1.trans hz.2).le, hb.2.le⟩)
    · by_cases h1 : R < z 1
      · exact Or.inr ⟨(hq0.trans hz.1).le, hb.1.le, h1.le, hb.2.le⟩
      · exact Or.inl (Or.inl (Or.inl ⟨by linarith [hz.1], le_of_not_gt h0,
          (hq1.trans hz.2).le, le_of_not_gt h1⟩))

end ParetoPeeling
