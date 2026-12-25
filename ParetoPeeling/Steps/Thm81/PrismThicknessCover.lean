import ParetoPeeling.Steps.Thm81.PrismCountableCover

/-! Simultaneous local estimates across countably many prism thicknesses. -/

open Set Filter MeasureTheory ProbabilityTheory Topology

namespace ParetoPeeling.HigherDim

/-- One constant and one almost-sure event work for every point of the open
intensity domain and every thickness in a countable family. -/
theorem poisson_ae_countable_thickness_local_prism_baseline {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {ι : Type*} [Countable ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (hU : IsOpen U)
    (δ : ι → ℝ) (hδ : ∀ t, 0 < δ t) (hδ1 : ∀ t, δ t ≤ 1)
    (hX : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ t, ∀ x ∈ U, ∃ (a : Space d) (R : ℝ),
      0 < R ∧ openPrism i j a (δ t) R ⊆ U ∧
      x ∈ openPrism i j a (δ t) (R / 512) ∧
      ∀ᶠ n in atTop, ∀ k : ℕ, (X n ω).Finite →
        (∀ z ∈ X n ω ∩ openPrism i j a (δ t) R,
          (k : ℝ) ≤ heightReal linfNorm (X n ω) z) →
        ∀ y : Space d, (∀ l, |y l| ≤ R / 256) →
          ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) +
            c * R * (δ t) ^ (1 / (d : ℝ)) ≤
            rescaledHeight linfNorm n (X n ω) (a + prismLinear i j (δ t) y) := by
  classical
  have hex : ∀ t (a : U), ∃ R : ℝ, 0 < R ∧ openPrism i j a.1 (δ t) R ⊆ U :=
    fun t a => exists_openPrism_subset_of_isOpen i j hji (δ t) (ne_of_gt (hδ t)) hU a.2
  choose R hR hsub using hex
  have hcover : ∀ t, U ⊆ ⋃ a : U, openPrism i j a.1 (δ t) (R t a / 512) := by
    intro t x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    have hh : ∀ k : Fin d, |(0 : Space d) k| < R t ⟨x, hx⟩ / 512 := by
      intro k
      simpa using (div_pos (hR t ⟨x, hx⟩) (by norm_num : (0 : ℝ) < 512))
    simpa using (mem_openPrism i j x (δ t) (R t ⟨x, hx⟩ / 512) hh)
  have hcount : ∀ t, ∃ S : Set U, S.Countable ∧ U ⊆ ⋃ a ∈ S,
      openPrism i j a.1 (δ t) (R t a / 512) := by
    intro t
    exact (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
      (fun a : U => openPrism i j a.1 (δ t) (R t a / 512))
      (fun a => isOpen_openPrism i j hji a.1 (δ t) (R t a / 512) (ne_of_gt (hδ t))) (hcover t)
  choose S hS hcoverS using hcount
  letI : ∀ t, Countable (S t) := fun t => (hS t).to_subtype
  obtain ⟨c, hc, he⟩ := poisson_ae_countable_open_prism_baseline i j hji X
    (fun p : Σ t, S t => p.2.1.1) (fun p => δ p.1) (fun p => R p.1 p.2.1)
    (fun p => hδ p.1) (fun p => hδ1 p.1) (fun p => hR p.1 p.2.1)
    (fun p => hsub p.1 p.2.1) hX
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with ω hω t x hx
  have hx' := hcoverS t hx
  simp only [mem_iUnion] at hx'
  obtain ⟨a, ha, hxa⟩ := hx'
  exact ⟨a.1, R t a, hR t a, hsub t a, hxa, hω ⟨t, ⟨a, ha⟩⟩⟩

end ParetoPeeling.HigherDim
