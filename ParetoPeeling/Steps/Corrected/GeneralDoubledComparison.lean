import ParetoPeeling.Steps.Corrected.GeneralContactHamiltonian
import ParetoPeeling.Steps.Corrected.GeneralInfSupersolution

/-! # Density comparison at a doubled contact -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- At a doubled contact, the finite-witness condition and exposed-cone
estimate force the supersolution density at a nearby minimizing point to be
at most `c / lam²`. -/
theorem doubled_maximum_density_comparison {φ : PlanarNorm}
    {U : Set Plane} {f a b : Plane → ℝ} {x y : Plane} {lam t ε B r c : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hc : 0 ≤ c)
    (hb : ∀ z, 0 ≤ b z) (hB : ∀ z, b z ≤ B) (hlsc : LowerSemicontinuous b)
    (hfw : HasFiniteWitnessProperty φ b)
    (hsuper : IsViscositySupersolution φ.effHamiltonian f U b)
    (hr : Real.sqrt (2 * ε * B) ≤ r) (hball : Metric.closedBall y r ⊆ U)
    (hmax : ∀ x' y' : Plane,
      a x' - lam * generalInfConvolution b ε y' - t / 2 * ‖x' - y'‖ ^ 2 ≤
        a x - lam * generalInfConvolution b ε y - t / 2 * ‖x - y‖ ^ 2)
    (hexposed : ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x → TouchesFromAbove ψ a x →
      ∀ p ∈ φ.cornerSet,
        0 < ⟪gradient ψ x, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x, φ.flatW p⟫_ℝ →
        BackwardConeDrop φ (fun z => (a z : EReal)) x p →
        ⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ ≤
          cross (φ.flatW p) (φ.flatV p) * c) :
    ∃ z ∈ U, dist z y ≤ Real.sqrt (2 * ε * B) ∧ lam ^ 2 * f z ≤ c := by
  obtain ⟨ψ, χ, hψ, hψt, hψg, hχ, hχt, hχg, hderiv⟩ :=
    doubled_maximum_infConvolution_hasFDerivAt hlam hε hb hlsc hmax
  have hgradb : gradient (generalInfConvolution b ε) y = gradient χ y := by
    simp only [gradient, hderiv.fderiv]
  have hgrad : gradient ψ x = lam • gradient (generalInfConvolution b ε) y := by
    rw [hgradb, hχg, hψg, smul_smul]
    congr 1
    field_simp
  have hupper := doubled_maximum_upper_hamiltonian hlam hc hmax
    (generalInfConvolution_hasFiniteWitnessProperty hfw hb hε) hderiv.differentiableAt hgrad
    (hexposed ψ hψ hψt)
  obtain ⟨z, hz, hdist, hlower⟩ :=
    generalInfConvolution_lowerTest_nearby hε hb hB hlsc hsuper hr hball hχ hχt
  refine ⟨z, hz, hdist, ?_⟩
  have heff := φ.effHamiltonian_smul hlam (gradient χ y)
  rw [← hgradb, ← hgrad] at heff
  have hmul := mul_le_mul_of_nonneg_left hlower (sq_nonneg lam)
  rw [← hgradb] at hmul
  rw [heff] at hupper
  exact hmul.trans hupper

end ParetoPeeling
