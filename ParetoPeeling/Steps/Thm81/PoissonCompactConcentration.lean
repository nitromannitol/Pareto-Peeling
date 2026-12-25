import ParetoPeeling.Steps.Thm81.SmallMassFinitePartition
import Mathlib.Analysis.SpecificLimits.Basic

/-! Poisson chain concentration on bounded measurable regions. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- Talagrand concentration for chains in a measurable subset of a compact
set, for locally finite intensity measures with null singletons. -/
theorem poisson_chain_level_bound_of_compact_cover
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    [IsLocallyFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ] [NullSingletonClass μ]
    (hX : IsPoissonPointProcess P X μ) (D K : Set (Space d))
    (hD : MeasurableSet D) (hfin : μ D < ∞) (hK : IsCompact K) (hDK : D ⊆ K)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} *
      P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  classical
  have hp : ∀ n : ℕ, ∃ (k : ℕ) (C : Fin k → Set (Space d)),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (⋃ i, C i) = D ∧ (∀ i, μ (C i) < ∞) ∧
      (∀ i, (μ (C i)).toReal ≤ 1 / ((n : ℝ) + 1)) ∧
      (∑ i, (μ (C i)).toReal ^ 2) ≤ (1 / ((n : ℝ) + 1)) * (μ D).toReal := by
    intro n
    apply exists_small_mass_finite_partition D K hD hfin hK hDK
    positivity
  choose k C hm hd hc hf hsmall hs using hp
  have hlim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (μ D).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (μ D).toReal
  have hmesh : Tendsto (fun n => ∑ i, (μ (C n i)).toReal ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hs hlim
  exact poisson_chain_level_bound_of_vanishing_partition hTal hX D (fun n => Fin (k n)) C
    hm hf hd hc hmesh r hr a b ha hab

end ParetoPeeling.HigherDim
