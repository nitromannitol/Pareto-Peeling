import ParetoPeeling.Steps.Thm81.BoundaryLocalSmall
import ParetoPeeling.Steps.Thm81.ExteriorLimits

/-! Boundary values of the half-relaxed peeling limits. -/

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- For any positive threshold, one almost-sure event gives the upper
half-relaxed limit bound at every point outside an efficient open domain. -/
theorem poisson_ae_upperPeelingLimit_le_outside {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ x ∉ U,
      upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x ≤ (ε : EReal) := by
  classical
  have hl : ∀ a : (Uᶜ : Set (Space d)), ∃ r : ℝ, 0 < r ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ y ∈ Metric.ball a.1 r, rescaledHeight linfNorm n (X n ω) y ≤ ε := by
    intro a
    exact poisson_exists_ae_eventually_local_small hd hU hbd hEff a.2 X hX hε
  choose r hr he using hl
  have hcover : Uᶜ ⊆ ⋃ a : (Uᶜ : Set (Space d)), Metric.ball a.1 (r a) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨S, hS, hsub⟩ := (HereditarilyLindelofSpace.isLindelof Uᶜ).elim_countable_subcover
    (fun a : (Uᶜ : Set (Space d)) => Metric.ball a.1 (r a)) (fun _ => isOpen_ball) hcover
  letI : Countable S := hS.to_subtype
  have hae : ∀ᵐ ω ∂P, ∀ a : S, ∀ᶠ n in atTop,
      ∀ y ∈ Metric.ball a.1.1 (r a.1), rescaledHeight linfNorm n (X n ω) y ≤ ε :=
    ae_all_iff.mpr (fun a => he a.1)
  filter_upwards [hae] with ω hω x hx
  have hx' := hsub hx
  simp only [mem_iUnion] at hx'
  obtain ⟨a, ha, hxa⟩ := hx'
  exact upperHalfRelaxedLimit_le_of_eventually_on_nhds _ (isOpen_ball.mem_nhds hxa) (hω ⟨a, ha⟩)

/-- Both half-relaxed peeling limits vanish simultaneously outside the
open efficient domain, almost surely. -/
theorem poisson_ae_peeling_halfRelaxedLimits_eq_zero_outside {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ x ∉ U,
      upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x = 0 ∧
      lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x = 0 := by
  have hae : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ x ∉ U,
      upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x ≤
        ((1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
    apply ae_all_iff.mpr
    intro m
    exact poisson_ae_upperPeelingLimit_le_outside hd hU hbd hEff X hX (by positivity)
  filter_upwards [hae] with ω hω x hx
  let u : ℕ → Space d → ℝ := fun n => rescaledHeight linfNorm n (X n ω)
  have hl : 0 ≤ lowerHalfRelaxedLimit u x := by
    apply lowerHalfRelaxedLimit_nonneg
    intro n y
    dsimp [u, rescaledHeight, heightReal]
    positivity
  have hm : lowerHalfRelaxedLimit u x ≤ upperHalfRelaxedLimit u x :=
    lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x
  have hu : upperHalfRelaxedLimit u x ≤ 0 := by
    by_contra hn
    have hp : (0 : EReal) < upperHalfRelaxedLimit u x := lt_of_not_ge hn
    obtain ⟨ε, hε, hlt⟩ := EReal.exists_between_coe_real hp
    have hε' : 0 < ε := by exact_mod_cast hε
    obtain ⟨m, hsmall⟩ := exists_nat_one_div_lt hε'
    have hle := hω m x hx
    have hlt' : (((1 / ((m : ℝ) + 1)) : ℝ) : EReal) < (ε : EReal) := by
      exact_mod_cast hsmall
    exact (not_lt_of_ge hle) (hlt'.trans hlt)
  exact ⟨le_antisymm hu (hl.trans hm), le_antisymm (hm.trans hu) hl⟩

end ParetoPeeling.HigherDim
