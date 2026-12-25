import ParetoPeeling.Proofs.Corrected.OnePairEstimate

/-! # Positive-slope Hamiltonian bound -/

open Filter Set Topology
open scoped ENNReal Pointwise InnerProductSpace

namespace ParetoPeeling

/-- At a positive-slope test the product of the directional derivatives is bounded
by the density times the oriented cone area. -/
theorem onePair_mul_le_cross_mul {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet)
    (hpair : φ.cornerSet = {p, -p}) {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hf : IsAdmissibleDensity U f) {A : ℕ → Set Plane}
    (hfin : ∀ n, (A n).Finite) {g : Plane → ℝ}
    (hgval : ∀ z : Plane, z 0 • φ.flatW p + z 1 • φ.flatV p ∈ U →
      g z = cross (φ.flatW p) (φ.flatV p) * f (z 0 • φ.flatW p + z 1 • φ.flatV p))
    (hchain : ∀ v' : Plane, 0 < v' 0 → 0 < v' 1 → ∀ x' : Plane,
      limsup (fun n : ℕ => (longestChain ((x' +ᵥ ndsSimplex v') ∩
        qLinearMap (φ.flatW p) (φ.flatV p) '' A n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        ((⨆ y ∈ x' +ᵥ ndsSimplex v', ENNReal.ofReal (g y)) /
          ENNReal.ofReal (v' 0 * v' 1)) ^ (1 / 2 : ℝ))
    {x₀ : Plane} (hx₀ : x₀ ∈ U) {ψ : Plane → ℝ} (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (A n)) x₀)
    (hv : 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ) (hw : 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ) :
    ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ ≤
      cross (φ.flatW p) (φ.flatV p) * f x₀ := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := ConeReduction.cross_flatW_flatV_pos hp
  have hP : 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ := mul_pos hv hw
  have hf0 : 0 < f x₀ := hf.2.1 x₀ hx₀
  let F := (f x₀ + ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ /
    cross (φ.flatW p) (φ.flatV p)) / 2
  have e : cross (φ.flatW p) (φ.flatV p) *
      (⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ /
        cross (φ.flatW p) (φ.flatV p)) =
      ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ := mul_div_cancel₀ _ hc.ne'
  have hlt' : f x₀ < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ /
      cross (φ.flatW p) (φ.flatV p) := by rw [lt_div_iff₀ hc]; linarith
  have hF : f x₀ < F := by dsimp [F]; linarith
  have hcF : cross (φ.flatW p) (φ.flatV p) * F <
      ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ := by dsimp [F]; linarith
  let s := Real.sqrt (cross (φ.flatW p) (φ.flatV p) * F /
    (⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    dsimp [s]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg (mul_pos hc (hf0.trans hF)).le hP.le) ((div_lt_one hP).2 hcF)
  have hkey := onePair_one_le hp hpair hU hf hfin hgval hchain hx₀ hψ htouch hv hw
    (τ := (1 - s) / 4) hF (by linarith) (by linarith)
  change 1 ≤ (1 + (1 - s) / 4) * s at hkey
  nlinarith

end ParetoPeeling
