import ParetoPeeling.Steps.Corrected.GeneralCompactComparison

/-! # Pathwise comparison for exposed-cone subsolutions -/

open Set Metric
open scoped InnerProductSpace

namespace ParetoPeeling

/-- A bounded upper semicontinuous function with zero exterior values lies
below each nonnegative finite-witness viscosity supersolution whenever it
satisfies the exposed-cone upper inequality. -/
theorem exposedCone_comparison {φ : PlanarNorm} {U : Set Plane}
    {f a b : Plane → ℝ} {A B : ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : ContinuousOn f U)
    (hfpos : ∀ x ∈ U, 0 < f x) (ha : UpperSemicontinuous a)
    (ha0 : ∀ x ∉ U, a x = 0) (hA : ∀ x, a x ≤ A)
    (hb : ∀ x, 0 ≤ b x) (hB : ∀ x, b x ≤ B)
    (hlsc : LowerSemicontinuous b) (hfw : HasFiniteWitnessProperty φ b)
    (hsuper : IsViscositySupersolution φ.effHamiltonian f U b)
    (hexposed : ∀ x ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x →
      TouchesFromAbove ψ a x → ∀ p ∈ φ.cornerSet,
        0 < ⟪gradient ψ x, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x, φ.flatW p⟫_ℝ →
        BackwardConeDrop φ (fun z => (a z : EReal)) x p →
        ⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ ≤
          cross (φ.flatW p) (φ.flatV p) * f x) : ∀ x, a x ≤ b x := by
  intro x₀
  by_contra h
  have hgap : 0 < a x₀ - b x₀ := by linarith
  let lam := 1 + (a x₀ - b x₀) / (2 * (b x₀ + 1))
  have hden : 0 < 2 * (b x₀ + 1) := by have := hb x₀; linarith
  have hlam : 1 < lam := by
    dsimp [lam]
    have := div_pos hgap hden
    linarith
  have hgaplam : 0 < a x₀ - lam * b x₀ := by
    dsimp [lam]
    have hh : (a x₀ - b x₀) / (2 * (b x₀ + 1)) * b x₀ < a x₀ - b x₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [hb x₀]
    linarith
  let d := (a x₀ - lam * b x₀) / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hgapd : d < a x₀ - lam * b x₀ := by dsimp [d]; linarith
  let E : Set Plane := {x | d ≤ a x}
  have hEU : E ⊆ U := by
    intro x hx
    by_contra hxU
    have := ha0 x hxU
    change d ≤ a x at hx
    linarith
  have hEclosed : IsClosed E := ha.isClosed_preimage d
  have hE : IsCompact E := isCompact_of_isClosed_isBounded hEclosed (hUb.subset hEU)
  have hxE : x₀ ∈ E := by
    change d ≤ a x₀
    have := mul_nonneg (show 0 ≤ lam by linarith) (hb x₀)
    linarith
  have hab : Bornology.IsBounded {x | 0 < a x} := hUb.subset (by
    intro x hx
    by_contra hxU
    have := ha0 x hxU
    change 0 < a x at hx
    linarith)
  exact no_positive_gap_of_compact_superlevel hU hE ⟨x₀, hxE⟩ hEU
    (fun _ hx => le_of_lt hx) hf hfpos ha hab hA hb hB hlsc hfw hsuper
    hlam hd.le hgapd hexposed

end ParetoPeeling
