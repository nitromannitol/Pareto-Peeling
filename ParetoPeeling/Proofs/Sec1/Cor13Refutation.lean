import ParetoPeeling.Steps.Sec1.Cor13Refutation
import ParetoPeeling.Proofs.Sec1.LevelSet
import ParetoPeeling.Proofs.Sec4.Prop43Refutation
import ParetoPeeling.Proofs.Sec1.Thm11
import ParetoPeeling.Steps.Sec4.Prop44
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution
import ParetoPeeling.Proofs.Sec7.PlanarGrowth
import ParetoPeeling.Proofs.Sec7.ReducedGrowth
import ParetoPeeling.Proofs.Sec7.DualTwo
import ParetoPeeling.Proofs.Sec7.Nonzero

/-! # Comparison for the refutation of Corollary 1.3 -/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling
namespace Prop43Refutation

universe u
open Lemma23Counterexample (ellOne)

/-- Comparison with the lower half-relaxed supersolution, using the global height bound. -/
theorem cor13RefComparisonStep_of_estimates (h42 : Lemma42LInfEstimateStmt.{u})
    (h44 : Prop44SupersolutionStmt.{u}) (hcomp : Lemma44ComparisonStmt) : Cor13RefComparisonStep.{u} := by
  intro lam hlam hlam1 Ω _ P _ X hX ū hsol
  have hadm := (prop43RefDensityStep_holds lam hlam hlam1).1
  have hfac := prop43RefEfficiencyStep_holds.1
  obtain ⟨C, -, hC⟩ := h42 ellOne domain (density lam) hfac isOpen_domain isBounded_domain hadm
  filter_upwards [hC Ω P X hX, h44 ellOne domain (density lam) hfac isOpen_domain isBounded_domain
    hadm Ω P X hX] with ω hωC hωsup
  let w : ℕ → Plane → ℝ := fun n => rescaledHeight ellOne n (X n ω)
  have hlow0 : ∀ x, (0 : EReal) ≤ lowerHalfRelaxedLimit w x :=
    le_lowerHalfRelaxedLimit_of_le fun n hn y => EReal.coe_nonneg.2 (by
      dsimp [w, rescaledHeight, heightReal]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _))
  have hupC : ∀ x, upperHalfRelaxedLimit w x ≤ C := upperHalfRelaxedLimit_le_of_limsup_le hωC
  have hlu := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit w
  let v : Plane → ℝ := fun x => (lowerHalfRelaxedLimit w x).toReal
  have hv : ∀ x, (v x : EReal) = lowerHalfRelaxedLimit w x := fun x => EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top C) ((hlu x).trans (hupC x)))
    (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hlow0 x))
  have hvfun : (fun x => (v x : EReal)) = lowerHalfRelaxedLimit w := funext hv
  have hsuperv : IsViscositySupersolution ellOne.effHamiltonian (density lam) domain v :=
    isViscositySupersolutionEReal_coe_iff.1 (by rw [hvfun]; exact hωsup)
  have hvlsc : LowerSemicontinuousOn v (closure domain) := lowerSemicontinuousOn_coe_ereal_iff.1
    (by rw [hvfun]; exact (lowerSemicontinuous_lowerHalfRelaxedLimit w).lowerSemicontinuousOn _)
  have hboundary : ∀ x ∈ frontier domain, ū x ≤ v x := by
    intro x hx
    rw [hsol.2.2 x hx]
    have h0 := hlow0 x
    rw [← hv x] at h0
    exact_mod_cast h0
  have hcmp := hcomp ellOne domain (density lam) isOpen_domain isBounded_domain hadm.2.1 hadm.2.2
    ū v hsol.1.upperSemicontinuousOn hvlsc hsol.2.1.2.1 hsuperv hboundary
  intro x hx
  have hcmp' : (ū x : EReal) ≤ lowerHalfRelaxedLimit w x := by
    rw [← hv x]
    exact EReal.coe_le_coe_iff.2 (hcmp x (ball0_subset_domain hx))
  exact hcmp'.trans (hlu x)

/-- The comparison bridge follows from the explicit longest-chain input. -/
theorem cor13RefComparisonStep_holds (hI : LongestChainBoxInput) : Cor13RefComparisonStep.{u} :=
  cor13RefComparisonStep_of_estimates
    (lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI))
    (prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21)
      (lemma72Exists lemma76) lemma73) lemma44_comparison

/-- A strict upper half-relaxed excess prevents Hausdorff convergence of all positive level sets. -/
theorem cor13RefHausdorffSeparationStep_holds : Cor13RefHausdorffSeparationStep := by
  intro φ U ū A x a hfin _ hcont hpos hlt hlim hconv
  let t : ℝ := (ū x + a) / 2
  have hut : ū x < t := by dsimp [t]; linarith
  have hta : t < a := by dsimp [t]; linarith
  have ht : 0 < t := lt_trans hpos hut
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.eventually (Iio_mem_nhds hut))
  have hclose : closure (geometricFlow U ū t) ⊆ (Metric.ball x ε)ᶜ := by
    apply closure_minimal ?_ Metric.isOpen_ball.isClosed_compl
    intro z hz hzball
    have hzt : t < ū z := by simpa [geometricFlow_eq] using hz.2
    have hzu : ū z < t := hball hzball
    exact (not_lt_of_ge hzt.le) hzu
  have hε4 : 0 < ε / 4 := by positivity
  have hevent := (hconv t ht).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε4))
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : upperHalfRelaxedLimit (fun n => rescaledHeight φ n (A n)) x ≤ (t : EReal) := by
    apply upperHalfRelaxedLimit_le_of_eventually hε4
    filter_upwards [hevent, hs.eventually_ge_atTop (1 / t)] with n hn hsn
    intro y hy
    by_contra hnval
    have hval : t < rescaledHeight φ n (A n) y := lt_of_not_ge hnval
    have hsnpos : 0 < Real.sqrt n := lt_of_lt_of_le (one_div_pos.2 ht) hsn
    have hk : 1 ≤ ⌊Real.sqrt n * t⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; rwa [div_le_iff₀ ht] at hsn)
    have hheight : (⌊Real.sqrt n * t⌋₊ : ℝ) ≤ heightReal φ (A n) y := by
      rw [LevelSet.rescaledHeight_eq_div_sqrt, lt_div_iff₀ hsnpos] at hval
      exact (Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) ht.le)).trans (by linarith)
    have hyp : y ∈ closure (peel φ (A n) ⌊Real.sqrt n * t⌋₊) :=
      subset_closure (LevelSet.mem_peel_of_le_heightReal (hfin n) hk hheight)
    obtain ⟨z, hz, hyz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hyp hn
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε4] at hyz
    have hyx : dist y x ≤ ε / 4 := by simpa [dist_eq_norm] using hy
    have hzx : dist z x < ε := by linarith [dist_triangle z y x, dist_comm z y]
    exact hclose hz (Metric.mem_ball.2 hzx)
  have : (a : EReal) ≤ (t : EReal) := hlim.trans hupper
  exact (not_le_of_gt hta) (EReal.coe_le_coe_iff.1 this)

/-- Refutation conditional on the remaining Hausdorff separation bridge. -/
theorem not_cor13LevelSetStmt_of_separation (hI : LongestChainBoxInput)
    (hS : Cor13RefHausdorffSeparationStep) : ¬ Cor13LevelSetStmt.{u} :=
  not_cor13_of_steps prop43RefHamiltonianStep_holds prop43RefDensityStep_holds prop43RefTouchingStep_holds
    (prop43RefBoundsStep_of_chainStep (prop43RefAntidiagChainStep_holds hI)) thm11PoissonRealizationStep
    prop43RefEfficiencyStep_holds (cor13RefComparisonStep_holds hI) hS
    (fun lam hlam hlam1 _ hsol _ hx =>
      LevelSet.pos_of_isViscositySolutionDirichlet isOpen_domain isBounded_domain
        (prop43RefDensityStep_holds lam hlam hlam1).1.2.1 hsol hx)

/-- Corollary 1.3 is false for the data of the counterexample to Proposition 4.3, from the longest-chain
input. -/
theorem not_cor13LevelSetStmt (hI : LongestChainBoxInput) : ¬ Cor13LevelSetStmt.{u} :=
  not_cor13LevelSetStmt_of_separation hI cor13RefHausdorffSeparationStep_holds

end Prop43Refutation
end ParetoPeeling
