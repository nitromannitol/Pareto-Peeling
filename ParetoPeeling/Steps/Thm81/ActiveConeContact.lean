import ParetoPeeling.Steps.Thm81.FiniteWitnessContact
import ParetoPeeling.Proofs.Thm81.ComparisonDecrease
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Active cone restrictions at lower viscosity contacts. -/

open Set Filter Topology
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- If a differentiable function has no strict increase in a strict cone,
its derivative is nonpositive throughout the corresponding closed cone. -/
theorem derivative_nonpos_of_no_strict_cone_increase {d : ℕ} (k : Fin d) (s : Bool)
    {ψ : Space d → ℝ} {x : Space d} (hψ : DifferentiableAt ℝ ψ x)
    {r : ℝ} (hr : 0 < r)
    (hmax : ∀ y ∈ Metric.ball x r, y - x ∈ strictCone k s → ψ y ≤ ψ x) :
    ∀ q ∈ linfCone k s, ⟪gradient ψ x, q⟫_ℝ ≤ 0 := by
  let S : Set (Space d) := insert x {y | y - x ∈ strictCone k s}
  have hlocal : IsLocalMaxOn ψ S x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)] with y hy hyball
    rcases hy with rfl | hy
    · exact le_rfl
    · exact hmax y hyball hy
  have hstrict : ∀ q ∈ strictCone k s, ⟪gradient ψ x, q⟫_ℝ ≤ 0 := by
    intro q hq
    have htangent : q ∈ posTangentConeAt S x := by
      apply mem_posTangentConeAt_of_frequently_mem
      have he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • q ∈ S := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        right
        have ht' : 0 < t := ht
        simpa using smul_mem_strictCone hq ht'
      exact he.frequently
    have hh := hlocal.hasFDerivWithinAt_nonpos hψ.hasFDerivAt.hasFDerivWithinAt htangent
    simpa only [← inner_gradient_left] using hh
  intro q hq
  let e : Space d := EuclideanSpace.single k (boolSgn s)
  have he : e ∈ strictCone k s := single_mem_strictCone k s
  have hs : ∀ n : ℕ, ⟪gradient ψ x, q + (1 / ((n : ℝ) + 1)) • e⟫_ℝ ≤ 0 := by
    intro n
    apply hstrict
    convert strictCone_add_linfCone (show signedCoord k s q = linfNorm q from hq) he
      (show (0 : ℝ) ≤ 1 by norm_num) (show 0 < 1 / ((n : ℝ) + 1) by positivity) using 1
    simp
  have ht : Tendsto (fun n : ℕ => q + (1 / ((n : ℝ) + 1)) • e) atTop (𝓝 q) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e)
  have hcont : Continuous (fun v : Space d => ⟪gradient ψ x, v⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hi := hcont.continuousAt.tendsto.comp ht
  exact le_of_tendsto hi (Filter.Eventually.of_forall hs)

/-- A differentiable lower test for a finite-witness function has at least
one active signed cone. -/
theorem exists_active_cone_of_finiteWitness_lower_test {d : ℕ} (i : Fin d)
    {b ψ : Space d → ℝ} (hb : HasFiniteWitnessProperty b)
    {x : Space d} (hψ : DifferentiableAt ℝ ψ x) {r : ℝ} (hr : 0 < r)
    (htest : ∀ y ∈ Metric.ball x r, ψ y ≤ b y) (heq : ψ x = b x) :
    ∃ ks : Fin d × Bool, ∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x, q⟫_ℝ ≤ 0 := by
  obtain ⟨ks, hks⟩ := exists_cone_no_strict_increase_of_finiteWitness i hb htest heq
  exact ⟨ks, derivative_nonpos_of_no_strict_cone_increase ks.1 ks.2 hψ hr hks⟩

/-- At a smooth lower viscosity contact, the test gradient is nonpositive
on at least one signed cone. -/
theorem exists_active_cone_of_finiteWitness_smooth_lower_test {d : ℕ} (i : Fin d)
    {b ψ : Space d → ℝ} (hb : HasFiniteWitnessProperty b)
    {x : Space d} (hψ : IsSmoothTestFunctionAt ψ x) {r : ℝ} (hr : 0 < r)
    (htest : ∀ y ∈ Metric.closedBall x r, ψ y ≤ b y) (heq : ψ x = b x) :
    ∃ ks : Fin d × Bool, ∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x, q⟫_ℝ ≤ 0 := by
  obtain ⟨W, hW, hdiff⟩ := hψ
  have hd : DifferentiableAt ℝ ψ x := (hdiff.contDiffAt hW).differentiableAt (by simp)
  exact exists_active_cone_of_finiteWitness_lower_test i hb hd hr
    (fun y hy => htest y (Metric.ball_subset_closedBall hy)) heq

end ParetoPeeling.HigherDim
