import ParetoPeeling.Statements.Section8
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Cone geometry for the three-dimensional diamond-prism construction

The inequalities below give quantitative margins for the six signed facet cones
used in the thin-domain analysis of Theorem 8.1. They do not establish the
probabilistic lower bound or the counterexample in Lean.
-/

namespace ParetoPeeling.Thm81

/-- An outer diamond-prism vertex witnesses the positive first, second, and
third fixed cones from any point of an inner diamond-prism cross-section.
Negation gives the corresponding three negative cones. -/
theorem diamond_prism_witness_margins {r R s v w : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hs : |s| ≤ 1)
    (hvw : |v| + 2 * |w| ≤ 2) :
    R - r ≤ R - r * s ∧
    R - r ≤ R + r * s ∧
    2 * (R - r) ≤ 2 * R - r * v - 2 * |r * w| ∧
    R - r ≤ 2 * (R - r * w) - |(R - r) * s| - |r * v| := by
  have hgap : 0 ≤ R - r := sub_nonneg.mpr (le_of_lt hR)
  have hs₁ : s ≤ 1 := le_trans (le_abs_self s) hs
  have hs₂ : -s ≤ 1 := le_trans (neg_le_abs s) hs
  have hv : v ≤ |v| := le_abs_self v
  have hw : w ≤ |w| := le_abs_self w
  have hs_mul : r * |s| ≤ r := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hs)]
  have hgap_mul : (R - r) * |s| ≤ R - r := by
    nlinarith [mul_nonneg hgap (sub_nonneg.mpr hs)]
  have hvw_mul : r * (|v| + 2 * |w|) ≤ 2 * r := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hvw)]
  simp only [abs_mul, abs_of_nonneg hr, abs_of_nonneg hgap]
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hs₁)]
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hs₂)]
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hv)]
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hw)]

end ParetoPeeling.Thm81


open MeasureTheory Filter Set
open scoped Topology

namespace ParetoPeeling.Thm81

abbrev Space3 := HigherDim.Space 3

/-- Thin diamond prism in the original coordinates. -/
def thinDomain (δ : ℝ) : Set Space3 :=
  {x | |x 0 - x 1| < δ ∧ |x 0 + x 1| < 1 ∧ |x 2| < 1}

/-- The admissibility of the thin domains for the ℓ∞ peeling problem. -/
def ThinDomainAdmissible : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → IsOpen (thinDomain δ) ∧
    Bornology.IsBounded (thinDomain δ) ∧
    HigherDim.IsParetoEfficient HigherDim.linfNorm (thinDomain δ)

/-- The proposed explicit viscosity solution, needed only through its center value. -/
def ThinDomainViscosityCenter : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ c : ℝ, 0 < c →
    ∃ v : Space3 → ℝ,
      HigherDim.IsViscositySolutionDirichlet HigherDim.linfHamiltonian c (thinDomain δ) v ∧
      v 0 = c ^ (1 / (4 : ℝ)) * Real.sqrt δ

/-- A coupled sequence of Poisson samples with the required lower growth at the origin.
The growth is required almost surely infinitely often; this is weaker than an
exponentially concentrated lower bound. -/
def ThinDomainPoissonGrowth : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (m : MeasurableSpace (ℕ → Set Space3))
      (P : @Measure (ℕ → Set Space3) m),
      ∃ _ : @IsProbabilityMeasure (ℕ → Set Space3) m P,
        (∀ n : ℕ, @HigherDim.IsPoissonPointProcess 3 _ m P (fun ω => ω n)
          (HigherDim.poissonIntensity (thinDomain δ) n)) ∧
        @Filter.Eventually _ (fun ω : ℕ → Set Space3 =>
          ∃ᶠ n : ℕ in atTop, κ * δ ^ (1 / (3 : ℝ)) ≤
            HigherDim.rescaledHeight HigherDim.linfNorm n (ω n) 0) (MeasureTheory.ae P)

/-- The elementary separation between the exponents one half and one third. -/
def ThinExponentSeparation : Prop :=
  ∀ c κ : ℝ, 0 < c → 0 < κ → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    c ^ (1 / (4 : ℝ)) * Real.sqrt δ < κ * δ ^ (1 / (3 : ℝ))

/-- Conditional reduction: the four named mathematical steps contradict the
quantifier order in the printed theorem. No step is asserted as an axiom. -/
theorem not_thm81_of_thin_domain_steps
    (hU : ThinDomainAdmissible) (hvis : ThinDomainViscosityCenter)
    (hgrowth : ThinDomainPoissonGrowth) (hsep : ThinExponentSeparation) :
    ¬ Thm81LInfConvergenceStmt.{0} := by
  intro hthm
  obtain ⟨c, hc, hthm⟩ := hthm 3 (by omega)
  obtain ⟨κ, hκ, hgrowth⟩ := hgrowth
  obtain ⟨δ, hδ, hδ1, hsmall⟩ := hsep c κ hc hκ
  obtain ⟨hopen, hbdd, heff⟩ := hU δ hδ hδ1
  obtain ⟨u, hu, hunique, hconv⟩ := hthm (thinDomain δ) hopen hbdd heff
  obtain ⟨v, hv, hv0⟩ := hvis δ hδ hδ1 c hc
  have hzero : (0 : Space3) ∈ closure (thinDomain δ) := by
    apply subset_closure
    simp [thinDomain, hδ]
  have heq : u 0 = c ^ (1 / (4 : ℝ)) * Real.sqrt δ := by
    rw [← hunique v hv hzero, hv0]
  obtain ⟨m, P, hP, hPoisson, hlower⟩ := hgrowth δ hδ hδ1
  letI : MeasurableSpace (ℕ → Set Space3) := m
  letI : IsProbabilityMeasure P := hP
  have hboth := (hconv (ℕ → Set Space3) P (fun n (ω : ℕ → Set Space3) => ω n) hPoisson).and hlower
  obtain ⟨ω, hω, hωlower⟩ := hboth.exists
  have htend := hω.tendsto_at hzero
  rw [heq] at htend
  have hevent : ∀ᶠ n in atTop,
      HigherDim.rescaledHeight HigherDim.linfNorm n (ω n) 0 < κ * δ ^ (1 / (3 : ℝ)) :=
    htend.eventually (Iio_mem_nhds hsmall)
  exact (hωlower.and_eventually hevent).exists.elim (fun _ hn => not_le_of_gt hn.2 hn.1)

end ParetoPeeling.Thm81
