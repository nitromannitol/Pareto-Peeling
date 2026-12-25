import ParetoPeeling.Steps.Corrected.GeneralQuadraticPath
import ParetoPeeling.Steps.Corrected.GeneralExposedCone

/-! # Simultaneous translations at a doubled-variable maximum -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- At a doubled-variable maximum, a strict decrease of the finite-witness
function along the backward cone transfers to the first function by moving
both variables by the same displacement. -/
theorem backwardConeDrop_of_doubled_maximum {φ : PlanarNorm}
    {a b : Plane → ℝ} {x y p : Plane} {lam κ : ℝ} (hlam : 0 < lam)
    (hmax : ∀ x' y' : Plane,
      a x' - lam * b y' - κ * ‖x' - y'‖ ^ 2 ≤ a x - lam * b y - κ * ‖x - y‖ ^ 2)
    (hfw : HasFiniteWitnessProperty φ b) (hp : p ∈ φ.cornerSet)
    (hb : DifferentiableAt ℝ b y)
    (hw : 0 < ⟪gradient b y, φ.flatW p⟫_ℝ)
    (hv : 0 < ⟪gradient b y, φ.flatV p⟫_ℝ) :
    BackwardConeDrop φ (fun z => (a z : EReal)) x p := by
  intro q hq hq0
  have hp' : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.2 hp
  obtain ⟨hwn, hvn⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
  have hq' : -q ∈ φ.flatCone (-p) := by
    rw [PlanarNorm.flatCone_neg]
    simpa only [Set.mem_neg, neg_neg] using hq
  have hw' : ⟪gradient b y, φ.flatW (-p)⟫_ℝ < 0 := by
    rw [hwn, inner_neg_right]; linarith
  have hv' : ⟪gradient b y, φ.flatV (-p)⟫_ℝ < 0 := by
    rw [hvn, inner_neg_right]; linarith
  have hdrop := hfw.strict_flatCone_drop hp' hb hw' hv' hq' (neg_ne_zero.mpr hq0)
  have htest := hmax (x - q) (y - q)
  have he : x - q - (y - q) = x - y := by abel
  rw [he] at htest
  have hreal : a (x - q) < a x := by
    have hdrop' : b (y - q) < b y := by simpa [sub_eq_add_neg] using hdrop
    have hmul := mul_lt_mul_of_pos_left hdrop' hlam
    linarith
  change (a (x - q) : EReal) < (a x : EReal)
  exact EReal.coe_lt_coe_iff.mpr hreal

end ParetoPeeling
