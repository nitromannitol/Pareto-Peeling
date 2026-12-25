import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeStep

/-! # The one-active-cone lower bound (A1): numerical bounds for the baseline

For a query `y` within `ζ` of the contact point, and a scale `ζ` controlling `‖Q0‖`, the radius
`oneConeRad` and the baseline `oneConeBase` are within an explicit multiple of `ζ` of their values
at the contact point. -/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- The chain radius is at most `ζ (1 + ‖e‖ + √d Nq)` when the query is within `ζ`. -/
theorem oneConeRad_le (e Q0 x0 y : Space d) {μ ζ Nq : ℝ} (hy : ‖y - x0‖ < ζ)
    (hμζ : μ ≤ ζ) (hQ : ‖Q0‖ ≤ ζ * Nq) :
    oneConeRad e Q0 x0 y μ ≤ ζ * (1 + ‖e‖ + Real.sqrt (d : ℝ) * Nq) := by
  unfold oneConeRad
  have h1 : μ * ‖e‖ ≤ ζ * ‖e‖ := mul_le_mul_of_nonneg_right hμζ (norm_nonneg e)
  have h2 : Real.sqrt (d : ℝ) * ‖Q0‖ ≤ Real.sqrt (d : ℝ) * (ζ * Nq) :=
    mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _)
  have h3 : ζ * (1 + ‖e‖ + Real.sqrt (d : ℝ) * Nq) =
      ζ + ζ * ‖e‖ + Real.sqrt (d : ℝ) * (ζ * Nq) := by ring
  rw [h3]
  linarith

/-- The baseline differs from the contact value `C0` by at most an explicit multiple of `ζ`,
plus the lower-test error `ε`. -/
theorem oneConeBase_abs_le (p e Q0 x0 y : Space d) (C0 μ η ε ζ Nq : ℝ)
    (hy : ‖y - x0‖ < ζ) (hμ : 0 ≤ μ) (hμζ : μ ≤ ζ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hQ : ‖Q0‖ ≤ ζ * Nq) (hζ : 0 ≤ ζ) :
    |oneConeBase p e Q0 x0 y C0 μ η ε - C0| ≤
      ζ * (‖p‖ * (Nq + 1 + ‖e‖) + η * (1 + ‖e‖ + Real.sqrt (d : ℝ) * Nq)) + ε := by
  have hR := oneConeRad_le e Q0 x0 y hy hμζ hQ
  have hRnn : 0 ≤ oneConeRad e Q0 x0 y μ := by
    unfold oneConeRad
    positivity
  have i1 : |⟪p, Q0⟫_ℝ| ≤ ‖p‖ * (ζ * Nq) :=
    (abs_real_inner_le_norm p Q0).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg p))
  have i2 : |⟪p, y - x0⟫_ℝ| ≤ ‖p‖ * ζ :=
    (abs_real_inner_le_norm p (y - x0)).trans (mul_le_mul_of_nonneg_left hy.le (norm_nonneg p))
  have i3 : |μ * ⟪p, e⟫_ℝ| ≤ ζ * (‖p‖ * ‖e‖) := by
    rw [abs_mul, abs_of_nonneg hμ]
    exact (mul_le_mul hμζ (abs_real_inner_le_norm p e) (abs_nonneg _) hζ)
  have i4 : η * oneConeRad e Q0 x0 y μ ≤ η * (ζ * (1 + ‖e‖ + Real.sqrt (d : ℝ) * Nq)) :=
    mul_le_mul_of_nonneg_left hR hη
  have i5 : 0 ≤ η * oneConeRad e Q0 x0 y μ := mul_nonneg hη hRnn
  have hexp : ζ * (‖p‖ * (Nq + 1 + ‖e‖) + η * (1 + ‖e‖ + Real.sqrt (d : ℝ) * Nq)) =
      ζ * ‖p‖ * Nq + ζ * ‖p‖ + ζ * (‖p‖ * ‖e‖) +
        η * (ζ * (1 + ‖e‖ + Real.sqrt (d : ℝ) * Nq)) := by ring
  have j1 : ‖p‖ * (ζ * Nq) = ζ * ‖p‖ * Nq := by ring
  have j2 : ‖p‖ * ζ = ζ * ‖p‖ := by ring
  rw [hexp]
  rw [j1] at i1
  rw [j2] at i2
  have hb1 := abs_le.1 i1
  have hb2 := abs_le.1 i2
  have hb3 := abs_le.1 i3
  unfold oneConeBase
  rw [abs_le]
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, i4, i5]

end ParetoPeeling.HigherDim
