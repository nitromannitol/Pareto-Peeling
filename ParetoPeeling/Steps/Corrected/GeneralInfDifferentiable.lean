import ParetoPeeling.Steps.Corrected.GeneralInfSupersolution
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Differentiability at a lower contact -/

open Set Filter Asymptotics
open scoped Topology InnerProductSpace

namespace ParetoPeeling

/-- A function squeezed locally between two differentiable supports that agree
at the contact is differentiable there, with the derivative of either support. -/
theorem hasFDerivAt_of_local_sandwich {l u v : Plane → ℝ} {x : Plane}
    (hl : DifferentiableAt ℝ l x) (hu : DifferentiableAt ℝ u x)
    (hlx : l x = v x) (hux : u x = v x)
    (hle : ∀ᶠ y in 𝓝 x, l y ≤ v y)
    (hue : ∀ᶠ y in 𝓝 x, v y ≤ u y) :
    HasFDerivAt v (fderiv ℝ l x) x := by
  have hmin : IsLocalMin (fun y => u y - l y) x := by
    filter_upwards [hle, hue] with y h₁ h₂
    simp only [hlx, hux, sub_self]
    linarith
  have heq : fderiv ℝ u x = fderiv ℝ l x := by
    have h := hmin.hasFDerivAt_eq_zero (hu.hasFDerivAt.sub hl.hasFDerivAt)
    exact sub_eq_zero.mp h
  apply hasFDerivAt_iff_isLittleO.mpr
  apply isLittleO_iff.mpr
  intro c hc
  have h₁ := (isLittleO_iff.mp hl.hasFDerivAt.isLittleO) hc
  have h₂ := (isLittleO_iff.mp hu.hasFDerivAt.isLittleO) hc
  filter_upwards [hle, hue, h₁, h₂] with y hle' hue' h₁' h₂'
  rw [heq] at h₂'
  simp only [Real.norm_eq_abs] at h₁' h₂' ⊢
  apply abs_le.mpr
  have h₁'' := abs_le.mp h₁'
  have h₂'' := abs_le.mp h₂'
  rw [hlx] at h₁''
  rw [hux] at h₂''
  constructor <;> linarith

/-- At any smooth lower contact the quadratic inf-convolution is
differentiable, with the derivative of the touching test. -/
theorem generalInfConvolution_hasFDerivAt_of_lowerTest {b ψ : Plane → ℝ} {ε : ℝ}
    (hb : ∀ x, 0 ≤ b x) (hlsc : LowerSemicontinuous b) (hε : 0 < ε)
    {x : Plane} (hψ : IsSmoothTestFunctionAt ψ x)
    (ht : TouchesFromBelow ψ (generalInfConvolution b ε) x) :
    HasFDerivAt (generalInfConvolution b ε) (fderiv ℝ ψ x) x := by
  obtain ⟨q, hq⟩ := generalInfConvolution_exists_minimizer hb hlsc hε x
  let z := x - q
  let u : Plane → ℝ := fun y => b z + ‖y - z‖ ^ 2 / (2 * ε)
  have hu : DifferentiableAt ℝ u x := by
    dsimp [u]
    simp_rw [← real_inner_self_eq_norm_sq]
    have hd : DifferentiableAt ℝ (fun y : Plane => y - z) x := by fun_prop
    have hi : DifferentiableAt ℝ (fun y : Plane => ⟪y - z, y - z⟫_ℝ) x := hd.inner ℝ hd
    apply DifferentiableAt.add
    · exact differentiableAt_const _
    · simp_rw [div_eq_mul_inv]
      exact hi.mul_const _
  have hux : u x = generalInfConvolution b ε x := by
    dsimp [u, z]
    have he : x - (x - q) = q := by abel
    rw [he, hq]
  have hue : ∀ᶠ y in 𝓝 x, generalInfConvolution b ε y ≤ u y := by
    apply Filter.Eventually.of_forall
    intro y
    have h := generalInfConvolution_le_competitor hb hε y (y - z)
    simpa [u] using h
  obtain ⟨r, hr, hle, heq⟩ := ht
  have hle' : ∀ᶠ y in 𝓝 x, ψ y ≤ generalInfConvolution b ε y := by
    filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
    exact hle y hy
  exact hasFDerivAt_of_local_sandwich hψ.differentiableAt hu heq hux hle' hue

end ParetoPeeling
