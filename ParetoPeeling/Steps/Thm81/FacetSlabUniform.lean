import ParetoPeeling.Steps.Thm81.FacetSlabRectangle

/-! Simultaneous chain bounds for the finitely many facets of a cone. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A single positive slab width gives the prescribed chain bound at every
non-axis facet, almost surely for all sufficiently large indices. -/
theorem poisson_exists_ae_all_facetSlab_chainHeight_lt {d : ℕ} (hd : 0 < d)
    (k : Fin d) (s : Bool) (x : Space d)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    {K : ℝ} (hK : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ j : Fin d, j ≠ k → ∀ b : Bool,
        coneLongestChain (linfCone k s)
          {z | z ∈ X n ω ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
            coneFacet k j s b (z - x) < 0} <
          (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  classical
  let I := {p : Fin d × Bool // p.1 ≠ k}
  have h : ∀ p : I, ∃ r : ℝ, 0 < r ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      coneLongestChain (linfCone k s)
        {z | z ∈ X n ω ∧ -2 * r ≤ coneFacet k p.1.1 s p.1.2 (z - x) ∧
          coneFacet k p.1.1 s p.1.2 (z - x) < 0} <
        (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
    intro p
    exact poisson_exists_ae_facetSlab_chainHeight_lt hd k p.1.1 s p.1.2 p.2 x hU hbd X hX hK
  choose R hR hE using h
  have hmin : ∀ J : Finset I, ∃ r : ℝ, 0 < r ∧ ∀ p ∈ J, r ≤ R p := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert p J hp ih =>
      obtain ⟨r, hr, hle⟩ := ih
      refine ⟨min r (R p), lt_min hr (hR p), ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle q hq)
  obtain ⟨r, hr, hrle⟩ := hmin Finset.univ
  refine ⟨r, hr, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ p : I, ∀ᶠ n in atTop,
      coneLongestChain (linfCone k s)
        {z | z ∈ X n ω ∧ -2 * R p ≤ coneFacet k p.1.1 s p.1.2 (z - x) ∧
          coneFacet k p.1.1 s p.1.2 (z - x) < 0} <
        (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := ae_all_iff.mpr hE
  filter_upwards [hall] with ω hω
  filter_upwards [Filter.eventually_all.mpr hω] with n hn
  intro j hj b
  let p : I := ⟨(j, b), hj⟩
  have hsub : {z | z ∈ X n ω ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
      coneFacet k j s b (z - x) < 0} ⊆
      {z | z ∈ X n ω ∧ -2 * R p ≤ coneFacet k j s b (z - x) ∧
        coneFacet k j s b (z - x) < 0} := by
    intro z hz
    refine ⟨hz.1, ?_, hz.2.2⟩
    have hle := hrle p (Finset.mem_univ p)
    linarith [hz.2.1]
  have hm : coneLongestChain (linfCone k s)
      {z | z ∈ X n ω ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
        coneFacet k j s b (z - x) < 0} ≤
      coneLongestChain (linfCone k s)
      {z | z ∈ X n ω ∧ -2 * R p ≤ coneFacet k j s b (z - x) ∧
        coneFacet k j s b (z - x) < 0} := by
    simp only [coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_mono _ _ _ hsub
  exact hm.trans_lt (hn p)

end ParetoPeeling.HigherDim
