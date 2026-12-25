import ParetoPeeling.Steps.Thm81.FactorialDecay
import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity

/-! Uniform geometric chain tails along a cone direction. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Along any signed-cone direction, chain tails decay geometrically once
length exceeds a fixed multiple of the scale. -/
theorem poisson_volume_linf_scaled_chain_geometric_tail {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (n : ℕ), 0 ≤ t → 0 < n → C * t ≤ n →
      P.real {ω | (n : ℕ∞) ≤ coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))} ≤ (1 / 2 : ℝ) ^ n := by
  let A : ℝ := |(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
    ∏ j, signedConeOrthantMap k s q j
  let B : ℝ := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  have hA : A ≤ B ^ d := (le_max_right _ _).trans
    (le_self_pow₀ hB (Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr ⟨k⟩)))
  refine ⟨2 * Real.exp 1 * B, by positivity, ?_⟩
  intro t n ht hn hscale
  refine poisson_volume_linf_chain_geometric_tail k s hX (t • q)
    (linfCone_smul_mem k s hq ht) (show 0 ≤ t * B by positivity) ?_ hn ?_
  · have hcoord (j : Fin d) : signedConeOrthantMap k s (t • q) j =
        t * signedConeOrthantMap k s q j := by
      simp only [signedConeOrthantMap, PiLp.smul_apply, smul_eq_mul]
      cases s <;> simp <;> split_ifs <;> ring
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    change _ * (t ^ d * _) ≤ (t * B) ^ d
    rw [mul_pow]
    have ht' : 0 ≤ t ^ d := pow_nonneg ht _
    dsimp [A] at hA
    nlinarith
  · nlinarith

end ParetoPeeling.HigherDim
