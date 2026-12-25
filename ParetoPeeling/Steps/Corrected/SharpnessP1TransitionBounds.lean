import ParetoPeeling.Steps.Corrected.SharpnessP1DensityUpper
import ParetoPeeling.Steps.Corrected.SharpnessP1BackgroundGeometry

/-! # Chain bounds for the transition strips -/

open Set MeasureTheory ProbabilityTheory Filter

namespace ParetoPeeling

universe u

/-- Any rectangle whose area is bounded by `ε * L` has the corresponding
chain upper bound for the smooth sharpness cloud. -/
theorem sharpnessP1_smooth_thin_rectangle_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (ε η R D L : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (a b : Plane) (ha : a 0 < b 0) (hb : a 1 < b 1)
    (harea : (b 0 - a 0) * (b 1 - a 1) ≤ ε * L)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ rect a b)).toNat : ℝ) ≤
        2 * Real.sqrt (ε * L) + δ := by
  have h := sharpnessP1_density_chain_scaled_upper hI U hU _
    (sharpnessP1_smoothDensity_contDiff ε η R D).continuous
    (fun x => hη.le.trans (sharpnessP1_smoothDensity_bounds hη1 x).1)
    (fun x => (sharpnessP1_smoothDensity_bounds hη1 x).2)
    a b ha hb (rect a b) (isClosed_rect _ _).measurableSet subset_rfl 1 one_pos
    (fun x _ => (sharpnessP1_smoothDensity_bounds hη1 x).2) Ω P X hX δ hδ
  filter_upwards [h] with ω hω
  filter_upwards [hω] with n hn
  have hs := Real.sqrt_le_sqrt harea
  simp only [one_mul] at hn
  linarith

/-- The four core transition strips have a common chain upper bound, on a
single almost-sure event. -/
theorem sharpnessP1_smooth_four_transition_bounds (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (ε η R D : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hR : 2 < R)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ a b : Plane, (a = pt (-R-ε) (-1-ε) ∧ b = pt (-R) 1 ∨
        a = pt (-R-ε) (-1-ε) ∧ b = pt 1 (-1) ∨
        a = pt 1 (-1) ∧ b = pt (1+ε) (R+ε) ∨
        a = pt (-1) R ∧ b = pt (1+ε) (R+ε)) →
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ rect a b)).toNat : ℝ) ≤
        2 * Real.sqrt (ε * (R + 1 + ε)) + δ := by
  have H : ∀ a b : Plane, a 0 < b 0 → a 1 < b 1 →
      (b 0 - a 0) * (b 1 - a 1) ≤ ε * (R + 1 + ε) →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ rect a b)).toNat : ℝ) ≤
          2 * Real.sqrt (ε * (R + 1 + ε)) + δ := by
    intro a b ha hb harea
    exact sharpnessP1_smooth_thin_rectangle_upper hI U hU ε η R D (R + 1 + ε)
      hη hη1 a b ha hb harea Ω P X hX δ hδ
  have h1 := H (pt (-R-ε) (-1-ε)) (pt (-R) 1)
    (by simp; linarith) (by simp; linarith) (by simp; nlinarith)
  have h2 := H (pt (-R-ε) (-1-ε)) (pt 1 (-1))
    (by simp; linarith) (by simp; linarith) (by simp; nlinarith)
  have h3 := H (pt 1 (-1)) (pt (1+ε) (R+ε))
    (by simp; linarith) (by simp; linarith) (by simp; nlinarith)
  have h4 := H (pt (-1) R) (pt (1+ε) (R+ε))
    (by simp; linarith) (by simp; linarith) (by simp; nlinarith)
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with n h1 h2 h3 h4
  intro a b h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end ParetoPeeling
