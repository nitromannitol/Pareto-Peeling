import ParetoPeeling.Steps.Corrected.GeneralDensityNeighborhood
import ParetoPeeling.Steps.Corrected.GeneralDoubledMaximum
import ParetoPeeling.Steps.Corrected.GeneralInfContinuity

/-! # Comparison on a compact positive superlevel set -/

open Set Metric
open scoped InnerProductSpace

namespace ParetoPeeling

/-- A positive gap contradicts the exposed-cone estimate when its superlevel
set is compactly contained in the domain. -/
theorem no_positive_gap_of_compact_superlevel {φ : PlanarNorm}
    {U E : Set Plane} {f a b : Plane → ℝ} {x₀ : Plane} {lam d A B : ℝ}
    (hU : IsOpen U) (hE : IsCompact E) (hne : E.Nonempty) (hEU : E ⊆ U)
    (hlevel : ∀ x, d < a x → x ∈ E)
    (hf : ContinuousOn f U) (hfpos : ∀ x ∈ U, 0 < f x)
    (ha : UpperSemicontinuous a) (hab : Bornology.IsBounded {x | 0 < a x})
    (hA : ∀ x, a x ≤ A) (hb : ∀ x, 0 ≤ b x) (hB : ∀ x, b x ≤ B)
    (hlsc : LowerSemicontinuous b) (hfw : HasFiniteWitnessProperty φ b)
    (hsuper : IsViscositySupersolution φ.effHamiltonian f U b)
    (hlam : 1 < lam) (hd : 0 ≤ d) (hgap : d < a x₀ - lam * b x₀)
    (hexposed : ∀ x ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x →
      TouchesFromAbove ψ a x → ∀ p ∈ φ.cornerSet,
        0 < ⟪gradient ψ x, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x, φ.flatW p⟫_ℝ →
        BackwardConeDrop φ (fun z => (a z : EReal)) x p →
        ⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ ≤
          cross (φ.flatW p) (φ.flatV p) * f x) : False := by
  obtain ⟨r, hr, hrcomp⟩ := exists_density_comparison_radius hU hE hne hEU hf hfpos hlam
  let R := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hB0 : 0 ≤ B := (hb x₀).trans (hB x₀)
  have hA0 : 0 ≤ A := by
    have := mul_nonneg (show 0 ≤ lam by linarith) (hb x₀)
    have := hA x₀
    linarith
  let ε := R ^ 2 / (4 * (B + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsq : 2 * ε * B ≤ R ^ 2 := by
    dsimp [ε]
    have hp : 0 < 4 * (B + 1) := by positivity
    have heq : 2 * (R ^ 2 / (4 * (B + 1))) * B =
        (2 * R ^ 2 * B) / (4 * (B + 1)) := by ring
    rw [heq, div_le_iff₀ hp]
    nlinarith [sq_nonneg R]
  have hsqrt : Real.sqrt (2 * ε * B) ≤ R := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hR.le, hsq⟩
  let t := 2 * (A + 1) / R ^ 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpenalty : A ≤ t / 2 * R ^ 2 := by
    dsimp [t]
    have hneR : R ^ 2 ≠ 0 := by positivity
    field_simp
    linarith
  have hbε := generalInfConvolution_bounds hb hε
  have hgapε : 0 < a x₀ - lam * generalInfConvolution b ε x₀ := by
    have := mul_le_mul_of_nonneg_left (hbε x₀).2 (show 0 ≤ lam by linarith)
    linarith
  obtain ⟨x, y, _, hmax⟩ := exists_global_doubled_maximum_of_bounded_positive
    ha hab (generalInfConvolution_continuous hb hlsc hB hε)
    (fun x => (hbε x).1) hA (by linarith) ht hR hpenalty hgapε
  have hgapε' : d < a x₀ - lam * generalInfConvolution b ε x₀ := by
    have := mul_le_mul_of_nonneg_left (hbε x₀).2 (show 0 ≤ lam by linarith)
    linarith
  obtain ⟨hxlevel, hxy⟩ := doubled_maximum_localization (by linarith) ht hR.le hd
    (fun x => (hbε x).1) hA hpenalty hgapε' hmax
  have hxE : x ∈ E := hlevel x hxlevel
  have hball : closedBall y R ⊆ U := by
    intro z hz
    have hzy : dist z y ≤ R := hz
    have hzx : dist z x < r := by
      have := dist_triangle z y x
      rw [dist_comm y x] at this
      dsimp [R] at *
      linarith
    exact (hrcomp x hxE z hzx).1
  obtain ⟨z, _, hzy, hle⟩ := doubled_maximum_density_comparison
    (show 0 < lam by linarith) hε (hfpos x (hEU hxE)).le hb hB hlsc hfw hsuper
    hsqrt hball hmax (hexposed x (hEU hxE))
  have hzx : dist z x < r := by
    have := dist_triangle z y x
    rw [dist_comm y x] at this
    dsimp [R] at *
    linarith
  have := (hrcomp x hxE z hzx).2
  linarith

end ParetoPeeling
