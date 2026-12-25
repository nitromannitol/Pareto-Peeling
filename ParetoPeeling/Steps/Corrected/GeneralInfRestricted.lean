import ParetoPeeling.Steps.Corrected.GeneralInfContinuity
import ParetoPeeling.Steps.Corrected.GeneralInfSupersolution

/-! # Restricted viscosity supersolution property of inf-convolution -/

open Set

namespace ParetoPeeling

/-- On points whose radius-`r` closed ball lies in the domain, the quadratic
inf-convolution is a viscosity supersolution with the local infimum of the
right-hand side, provided the minimizing radius is at most `r`. -/
theorem generalInfConvolution_restrictedSupersolution {φ : PlanarNorm}
    {U : Set Plane} {f b : Plane → ℝ} {ε B r : ℝ} (hε : 0 < ε)
    (hb : ∀ x, 0 ≤ b x) (hB : ∀ x, b x ≤ B) (hlsc : LowerSemicontinuous b)
    (hsuper : IsViscositySupersolution φ.effHamiltonian f U b)
    (hr : Real.sqrt (2 * ε * B) ≤ r)
    (hf : ∀ x, BddBelow (f '' Metric.closedBall x r)) :
    IsViscositySupersolution φ.effHamiltonian
      (fun x => sInf (f '' Metric.closedBall x r))
      {x | Metric.closedBall x r ⊆ U} (generalInfConvolution b ε) := by
  refine ⟨(generalInfConvolution_continuous hb hlsc hB hε).lowerSemicontinuous.lowerSemicontinuousOn _, ?_⟩
  intro x hx ψ hψ ht
  obtain ⟨y, _, hy, htest⟩ := generalInfConvolution_lowerTest_nearby hε hb hB hlsc hsuper hr hx hψ ht
  have hyball : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall]
    exact hy.trans hr
  exact (csInf_le (hf x) ⟨y, hyball, rfl⟩).trans htest

end ParetoPeeling
