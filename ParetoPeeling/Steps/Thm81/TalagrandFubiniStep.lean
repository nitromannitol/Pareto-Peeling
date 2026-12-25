import ParetoPeeling.Steps.Thm81.TalagrandMomentAssembly
import Mathlib.MeasureTheory.Integral.Prod

/-! # Fubini step for product moments

A measurable fiberwise moment bound integrates to the reciprocal bound
for the product moment.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- Integrating the fiberwise estimates bounds the product exponential moment. -/
theorem product_integral_exp_le_of_fiber_bounds
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (q : Y → ℝ) (H : X × Y → ℝ) (a p : ℝ) (ha : 0 < a) (hp : 0 < p)
    (hq : Integrable q ν)
    (hH : Integrable (fun z => Real.exp (H z)) (μ.prod ν))
    (hmean : (∫ y, q y ∂ν) = a)
    (hfiber : ∀ y, (∫ x, Real.exp (H (x, y)) ∂μ) ≤ (2 - q y / p) / p) :
    (∫ z, Real.exp (H z) ∂(μ.prod ν)) ≤ a⁻¹ := by
  rw [integral_prod_symm _ hH]
  exact integral_le_of_talagrand_fibers ν q
    (fun y => ∫ x, Real.exp (H (x, y)) ∂μ) a p ha hp hq
    hH.integral_prod_right hmean hfiber

end ParetoPeeling.HigherDim
