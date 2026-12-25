import ParetoPeeling.Steps.Thm81.MovingIntervalAux
import ParetoPeeling.Steps.Thm81.Chains

/-! # Proofs of the named inputs L5a and L5b (rational density and continuity of the shape)

`Thm81RationalDenseLinf` (L5a): each coordinate is approximated by a rational number within `δ`,
and the sup-norm of the difference is then below `δ`.

`Thm81ShapeContinuousLinf` (L5b): `g` is continuous at an interior point `q` of the cone. The
Euclidean norm is at most `(d + 1)` times the sup-norm, so a sup-norm ball of radius
`δ0 / (d + 1)` about `q` lies in the Euclidean ball of radius `δ0`, where `g` varies by less
than `ε`. -/

open Set Filter Topology

namespace ParetoPeeling.HigherDim

theorem thm81RationalDenseLinf_holds : Thm81RationalDenseLinf := by
  intro d v δ hδ
  have hex : ∀ j : Fin d, ∃ c : ℚ, v j - δ / 2 < (c : ℝ) ∧ (c : ℝ) < v j + δ / 2 := by
    intro j
    obtain ⟨c, h1, h2⟩ := exists_rat_btwn (show v j - δ / 2 < v j + δ / 2 by linarith)
    exact ⟨c, h1, h2⟩
  choose c hc using hex
  refine ⟨c, ?_⟩
  have hpi : ∀ f : Fin d → ℝ, (∀ j, |f j| ≤ δ / 2) → ‖f‖ < δ := by
    intro f hf
    have h2 : ‖f‖ ≤ δ / 2 :=
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => by
        simpa [Real.norm_eq_abs] using hf j
    linarith
  unfold linfNorm
  apply hpi
  intro j
  simp only [ratPoint, WithLp.ofLp_sub, Pi.sub_apply]
  rw [abs_sub_le_iff]
  constructor <;> linarith [hc j]

lemma miAux_norm_le_linfNorm {d : ℕ} (x : Space d) :
    ‖x‖ ≤ ((d : ℝ) + 1) * linfNorm x := by
  have hL : 0 ≤ linfNorm x := by
    unfold linfNorm
    exact norm_nonneg _
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * linfNorm x ^ 2 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, linfNorm x ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖x i‖ ≤ linfNorm x := by
            rw [Real.norm_eq_abs]
            exact abs_coordinate_le_linfNorm x i
          gcongr
      _ = (d : ℝ) * linfNorm x ^ 2 := by simp
      _ ≤ ((d : ℝ) + 1) ^ 2 * linfNorm x ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hsq : ∑ i, ‖x i‖ ^ 2 ≤ (((d : ℝ) + 1) * linfNorm x) ^ 2 := by
    rw [mul_pow]
    exact hsum
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt ((((d : ℝ) + 1) * linfNorm x) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = ((d : ℝ) + 1) * linfNorm x := Real.sqrt_sq (by positivity)

theorem thm81ShapeContinuousLinf_holds : Thm81ShapeContinuousLinf := by
  intro d k s g q hg hq ε hε
  have hK : linfCone k s ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 hq
  have hgc : ContinuousAt g q := hg.continuousAt hK
  obtain ⟨δ0, hδ0, hball⟩ := Metric.continuousAt_iff.1 hgc ε hε
  have hC : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine ⟨δ0 / ((d : ℝ) + 1), div_pos hδ0 hC, fun w hw => ?_⟩
  have hdist : dist w q < δ0 := by
    rw [dist_eq_norm]
    calc ‖w - q‖ ≤ ((d : ℝ) + 1) * linfNorm (w - q) := miAux_norm_le_linfNorm (w - q)
      _ < ((d : ℝ) + 1) * (δ0 / ((d : ℝ) + 1)) := mul_lt_mul_of_pos_left hw hC
      _ = δ0 := by field_simp
  have h := hball hdist
  rwa [Real.dist_eq] at h

end ParetoPeeling.HigherDim
