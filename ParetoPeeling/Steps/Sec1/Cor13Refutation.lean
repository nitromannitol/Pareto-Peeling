import ParetoPeeling.Steps.Sec4.Prop43Refutation
import ParetoPeeling.Steps.Sec1.Cor13

/-!
# Reduction of the refutation of Corollary 1.3

The two remaining bridges are stated separately: comparison of a Dirichlet solution with the upper half-relaxed
limit, and the geometric consequence of a strict excess of that limit. Neither bridge assumes the corollary.
-/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling
namespace Prop43Refutation

universe u
open Lemma23Counterexample (ellOne)

/-- Comparison with the lower half-relaxed supersolution, followed by `u_* ≤ u^*`, on the ball `B̄(0, 1/10)` of
the counterexample to Proposition 4.3. -/
def Cor13RefComparisonStep : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam ≤ 1 →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n)
        (poissonIntensity domain fun x => (n : ℝ) * density lam x)) →
      ∀ ū : Plane → ℝ, IsViscositySolutionDirichlet ellOne.effHamiltonian (density lam) domain ū →
        ∀ᵐ ω ∂P, ∀ x ∈ ball0, (ū x : EReal) ≤
          upperHalfRelaxedLimit (fun n => rescaledHeight ellOne n (X n ω)) x

/-- A strict excess of the upper half-relaxed limit at an interior point obstructs Hausdorff convergence at a
positive level, provided the proposed arrival time is positive and continuous there and the point sets are finite. -/
def Cor13RefHausdorffSeparationStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (ū : Plane → ℝ) (A : ℕ → Set Plane) (x : Plane) (a : ℝ),
    (∀ n, (A n).Finite) → x ∈ U → ContinuousAt ū x → 0 < ū x → ū x < a →
    (a : EReal) ≤ upperHalfRelaxedLimit (fun n => rescaledHeight φ n (A n)) x →
    ¬ ∀ t : ℝ, 0 < t →
      TendstoHausdorff (fun n => closure (peel φ (A n) ⌊Real.sqrt n * t⌋₊))
        (closure (geometricFlow U ū t))

/-- Reduction of the refutation to the comparison and Hausdorff separation bridges. -/
theorem not_cor13_of_steps (hH : Prop43RefHamiltonianStep) (hD : Prop43RefDensityStep)
    (hT : Prop43RefTouchingStep) (hB : Prop43RefBoundsStep.{u}) (hR : Thm11PoissonRealizationStep.{u})
    (hE : Prop43RefEfficiencyStep) (hC : Cor13RefComparisonStep.{u})
    (hS : Cor13RefHausdorffSeparationStep)
    (hpos : ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ ū : Plane → ℝ,
      IsViscositySolutionDirichlet ellOne.effHamiltonian (density lam) domain ū →
      ∀ x ∈ domain, 0 < ū x) : ¬ Cor13LevelSetStmt.{u} := by
  intro h13
  obtain ⟨lam, hlam, hlam1, hbd⟩ := hB
  obtain ⟨hadm, hsmall⟩ := hD lam hlam hlam1
  obtain ⟨hfac, heff, hcomp⟩ := hE
  obtain ⟨ū, hsol, -, -, -, hconv⟩ :=
    h13 ellOne domain (density lam) hfac isOpen_domain isBounded_domain heff hcomp hadm
  obtain ⟨Ω, _, P, _, X, hX⟩ := hR domain (density lam) isOpen_domain isBounded_domain hadm
  haveI : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  have hfin := ae_forall_finite_and_subset isOpen_domain isBounded_domain hadm hX
  obtain ⟨ω, ⟨⟨⟨hωconv, hωbd⟩, hωcmp⟩, hωfin⟩⟩ :=
    (((hconv Ω P X hX).and (hbd Ω P X hX)).and (hC lam hlam hlam1 Ω P X hX ū hsol)).and hfin |>.exists
  have hub : ∀ x ∈ ball0, (ū x : EReal) ≤
      ((Real.sqrt lam * (lowerProfile x + 1 / 200) : ℝ) : EReal) :=
    fun x hx => (hωcmp x hx).trans (hωbd x hx).2
  have hsub : IsViscositySubsolutionEReal ellOne.effHamiltonian (density lam) domain
      (fun x => (ū x : EReal)) := isViscositySubsolutionEReal_coe_iff.2 hsol.2.1.2.1
  have hex : ∃ x ∈ ball0, ū x < Real.sqrt lam * lowerProfile x := by
    by_contra hn
    push Not at hn
    apply hT (Real.sqrt lam) (Real.sqrt_pos.2 hlam) ellOne.effHamiltonian (density lam) domain
      (fun x => (ū x : EReal)) ball0_subset_domain
      (fun x hx => by rw [Real.sq_sqrt hlam.le]; exact hsmall x hx) hH ?_ hsub
    exact fun x hx => ⟨EReal.coe_le_coe_iff.2 (hn x hx), hub x hx⟩
  obtain ⟨x, hx, hxlt⟩ := hex
  have hxU := ball0_subset_domain hx
  have hnhds : closure domain ∈ 𝓝 x :=
    mem_of_superset (isOpen_domain.mem_nhds hxU) subset_closure
  exact hS ellOne domain ū (fun n => X n ω) x (Real.sqrt lam * lowerProfile x)
    (fun n => hωfin.1 n) hxU (hsol.1.continuousAt hnhds) (hpos lam hlam hlam1 ū hsol x hxU)
    hxlt (hωbd x hx).1 hωconv

end Prop43Refutation
end ParetoPeeling
