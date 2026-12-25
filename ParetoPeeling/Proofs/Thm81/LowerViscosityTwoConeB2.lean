import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeB1
import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeReflectPoisson

/-! # The same-sign pattern of the two-active-cone case (B2)

Let `e = reflectLin j`, which negates coordinate `j`. If a smooth lower test `ψ` at `x0` has
derivative `c0 * (v k + v j)`, then the reflected test `ψ ∘ e` at `e x0` has derivative
`c0 * (v k - v j)`, the thin pattern. The reflected cloud `e '' X n` is a Poisson cloud of intensity
`poissonIntensity (e '' U) n` on the open, bounded, Pareto-efficient set `e '' U`, and its lower
half-relaxed limit is the reflected limit. So `twoCone_B1_ae`, applied to the reflected cloud,
excludes the same-sign pattern almost surely. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- A smooth test function is differentiable at its point. -/
theorem twoCone_differentiableAt_of_smooth {d : ℕ} {ψ : Space d → ℝ} {x : Space d}
    (h : IsSmoothTestFunctionAt ψ x) : DifferentiableAt ℝ ψ x := by
  obtain ⟨V, hV, hcd⟩ := h
  exact (hcd.contDiffAt hV).differentiableAt (by simp)

/-- The same-sign derivative of `ψ` becomes the opposite-sign derivative of the reflected test,
because the reflection fixes coordinate `k` and negates coordinate `j`. -/
theorem twoCone_fderiv_reflect {d : ℕ} {j k : Fin d} (hjk : j ≠ k) {ψ : Space d → ℝ}
    {x0 : Space d} {c0 : ℝ} (hdiff : DifferentiableAt ℝ ψ x0)
    (hc0 : ∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k + v j)) :
    ∀ v : Space d, fderiv ℝ (fun w => ψ (reflectLin j w)) (reflectLin j x0) v =
      c0 * (v k - v j) := by
  intro v
  have hdiff' : DifferentiableAt ℝ ψ (reflectLin j (reflectLin j x0)) := by
    rw [reflectLin_reflectLin]
    exact hdiff
  have h1 : reflectLin j v k = v k := by
    rw [reflectLin_apply, if_neg hjk.symm]
  have h2 : reflectLin j v j = -v j := by
    rw [reflectLin_apply, if_pos rfl]
  rw [fderiv_reflectLin_comp j ψ (reflectLin j x0) v hdiff', reflectLin_reflectLin,
    hc0 (reflectLin j v), h1, h2]
  ring

/-- **B2.** For a fixed pair `k ≠ j`, almost surely no smooth lower test of the lower half-relaxed
limit at a positive point of `U` has derivative `c0 * (v k + v j)`. -/
theorem twoCone_B2_ae {d : ℕ} (hd : 2 ≤ d) (k j : Fin d) (hjk : j ≠ k)
    (U : Set (Space d)) (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ x0 ∈ U, ∀ ψ : Space d → ℝ,
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0 →
      IsSmoothTestFunctionAt ψ x0 →
      (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r,
        ψ y ≤ (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal) →
      ψ x0 = (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal →
      ∀ c0 : ℝ, (∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k + v j)) → False := by
  have hY : ∀ n : ℕ, 1 ≤ n →
      IsPoissonPointProcess P (fun ω => reflectLin j '' X n ω)
        (poissonIntensity (reflectLin j '' U) n) :=
    fun n hn => isPoissonPointProcess_reflectLin_image j hU (hX n hn)
  have hB1 := twoCone_B1_ae hd k j hjk (reflectLin j '' U) (isOpen_reflectLin_image j hU)
    (isBounded_reflectLin_image j hbd) (isParetoEfficient_reflectLin_image j hEff)
    (fun n ω => reflectLin j '' X n ω) hY
  filter_upwards [hB1] with ω hω
  have hY_eq : ∀ y : Space d,
      lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (reflectLin j '' X n ω)) y =
        lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) (reflectLin j y) :=
    fun y => lowerHalfRelaxedLimit_reflectLin_image j (fun n => X n ω) y
  intro x0 hx0 ψ hpos hsm htouch heq c0 hc0
  have hdiff : DifferentiableAt ℝ ψ x0 := twoCone_differentiableAt_of_smooth hsm
  have hsm' : IsSmoothTestFunctionAt (fun w => ψ (reflectLin j w)) (reflectLin j x0) :=
    isSmoothTestFunctionAt_reflectLin j ψ (reflectLin j x0)
      (by rw [reflectLin_reflectLin]; exact hsm)
  have hpos' : 0 < lowerHalfRelaxedLimit
      (fun n => rescaledHeight linfNorm n (reflectLin j '' X n ω)) (reflectLin j x0) := by
    rw [hY_eq, reflectLin_reflectLin]
    exact hpos
  have htouch' : ∃ r > 0, ∀ y ∈ Metric.closedBall (reflectLin j x0) r,
      ψ (reflectLin j y) ≤
        (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (reflectLin j '' X n ω)) y).toReal := by
    obtain ⟨r, hr, hball⟩ := htouch
    refine ⟨r, hr, fun y hy => ?_⟩
    have hdist : dist (reflectLin j y) x0 ≤ r := by
      have h1 : dist y (reflectLin j x0) ≤ r := Metric.mem_closedBall.1 hy
      have h2 := dist_reflectLin j y (reflectLin j x0)
      rw [reflectLin_reflectLin] at h2
      rw [h2]
      exact h1
    rw [hY_eq y]
    exact hball (reflectLin j y) (Metric.mem_closedBall.2 hdist)
  have heq' : ψ (reflectLin j (reflectLin j x0)) = (lowerHalfRelaxedLimit
      (fun n => rescaledHeight linfNorm n (reflectLin j '' X n ω)) (reflectLin j x0)).toReal := by
    rw [reflectLin_reflectLin, hY_eq, reflectLin_reflectLin]
    exact heq
  exact hω (reflectLin j x0) (Set.mem_image_of_mem _ hx0) (fun w => ψ (reflectLin j w)) hpos'
    hsm' htouch' heq' c0 (twoCone_fderiv_reflect hjk hdiff hc0)

end ParetoPeeling.HigherDim
