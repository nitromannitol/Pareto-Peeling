import ParetoPeeling.Steps.Thm81.PoissonFiniteConcentration

/-! Removing the collision error along refinements of a measurable partition. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- Finite-cell concentration passes to the full Poisson chain when disjoint
finite partitions cover the same region and their squared masses vanish. -/
theorem poisson_chain_level_bound_of_vanishing_partition
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (D : Set (Space d))
    (ι : ℕ → Type) [∀ n, Fintype (ι n)]
    (C : ∀ n, ι n → Set (Space d))
    (hC : ∀ n i, MeasurableSet (C n i)) (hfin : ∀ n i, μ (C n i) < ∞)
    (hdisj : ∀ n, Pairwise (Function.onFun Disjoint (C n)))
    (hcover : ∀ n, (⋃ i, C n i) = D)
    (hmesh : Tendsto (fun n => ∑ i, (μ (C n i)).toReal ^ 2) atTop (𝓝 0))
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} *
      P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  classical
  let q : ℝ := Real.exp (-(((a : ℝ) - b)^2) / (4 * a))
  let δ : ℕ → ℝ := fun n => ∑ i, (μ (C n i)).toReal ^ 2
  have hlim : Tendsto (fun n => q + 2 * δ n + (δ n)^2) atTop (𝓝 q) := by
    have hm : Tendsto δ atTop (𝓝 0) := hmesh
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hm)).add (hm.pow 2)
  apply ge_of_tendsto hlim
  filter_upwards [] with n
  have h := poisson_chain_level_bound_finite_cells hTal hX (C n) (hC n) (hfin n)
    (hdisj n) r hr a b ha hab
  simpa [q, δ, hcover n] using h

end ParetoPeeling.HigherDim
