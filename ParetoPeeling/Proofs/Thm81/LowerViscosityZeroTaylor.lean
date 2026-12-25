import ParetoPeeling.Steps.Thm81.OpenPrism
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure

/-! # Deterministic lemmas for the zero-gradient case (A0)

* `thm81IsSmoothTestFunctionAt_differentiableAt`: a smooth test is differentiable at its point.
* `fderiv_eq_zero_of_gradient_eq_zero` and `exists_ball_abs_sub_le_of_fderiv_zero`: where the
  gradient vanishes, the first-order remainder is `o(‖y - x‖)`, so `|ψ y - ψ x| ≤ ε ‖y - x‖` near `x`.
* `linfNorm_sub_le_of_mem_openPrism_one`: a point of the unit-thickness prism of radius `R` about
  `a` lies within sup-norm distance `R` of `a`. -/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

theorem thm81IsSmoothTestFunctionAt_differentiableAt {d : ℕ} {ψ : Space d → ℝ} {x : Space d}
    (h : IsSmoothTestFunctionAt ψ x) : DifferentiableAt ℝ ψ x := by
  obtain ⟨V, hV, hcd⟩ := h
  exact (hcd.contDiffAt hV).differentiableAt (by simp)

theorem fderiv_eq_zero_of_gradient_eq_zero {d : ℕ} {ψ : Space d → ℝ} {x : Space d}
    (h : gradient ψ x = 0) : fderiv ℝ ψ x = 0 := by
  have h' := congrArg (InnerProductSpace.toDual ℝ (Space d)) h
  simpa [gradient] using h'

theorem eventually_abs_sub_le_of_fderiv_zero {d : ℕ} {ψ : Space d → ℝ} {x : Space d}
    (hψ : DifferentiableAt ℝ ψ x) (h0 : fderiv ℝ ψ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |ψ y - ψ x| ≤ ε * ‖y - x‖ := by
  have h := (Asymptotics.isLittleO_iff.mp hψ.hasFDerivAt.isLittleO) hε
  filter_upwards [h] with y hy
  simpa [h0, Real.norm_eq_abs] using hy

theorem exists_ball_abs_sub_le_of_fderiv_zero {d : ℕ} {ψ : Space d → ℝ} {x : Space d}
    (hψ : DifferentiableAt ℝ ψ x) (h0 : fderiv ℝ ψ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y : Space d, dist y x < ρ → |ψ y - ψ x| ≤ ε * ‖y - x‖ :=
  Metric.eventually_nhds_iff.1 (eventually_abs_sub_le_of_fderiv_zero hψ h0 hε)

theorem prism_coord_abs_le {d : ℕ} (i j : Fin d) (hji : j ≠ i) {w : Space d} {R : ℝ}
    (hw : ∀ k, |w k| ≤ R) (l : Fin d) : |(prismLinear i j 1 w) l| ≤ R := by
  by_cases hli : l = i
  · rw [hli, prismLinear_first]
    have h1 := hw i
    have h2 := hw j
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  by_cases hlj : l = j
  · rw [hlj, prismLinear_second i j hji]
    have h1 := hw i
    have h2 := hw j
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · rw [prismLinear_other i j l hli hlj]
    exact hw l

theorem linfNorm_sub_le_of_mem_openPrism_one {d : ℕ} (i j : Fin d) (hji : j ≠ i) {a z : Space d}
    {R : ℝ} (hR : 0 ≤ R) (hz : z ∈ openPrism i j a 1 R) : linfNorm (z - a) ≤ R := by
  simp only [openPrism, Set.mem_image, Set.mem_setOf_eq] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [add_sub_cancel_left]
  apply linfNorm_le_of_forall_abs_le hR
  intro l
  exact prism_coord_abs_le i j hji (fun k => (hw k).le) l

end ParetoPeeling.HigherDim
