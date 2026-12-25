import ParetoPeeling.Steps.Thm81.OpenPrismGrowth
import ParetoPeeling.Steps.Thm81.PositivePeelingLimit

/-! Countable local prism estimates on an open domain. -/

open Set Filter MeasureTheory ProbabilityTheory Topology

namespace ParetoPeeling.HigherDim

/-- Small translated prisms centered at a point of an open set lie in the set. -/
theorem exists_openPrism_subset_of_isOpen {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : δ ≠ 0) {U : Set (Space d)} (hU : IsOpen U)
    {a : Space d} (ha : a ∈ U) :
    ∃ R : ℝ, 0 < R ∧ openPrism i j a δ R ⊆ U := by
  let f : Space d → Space d := fun z => a + prismLinear i j δ z
  have hf : Continuous f := by
    have h : Continuous (fun z : Space d => prismLinear i j δ z) :=
      (prismEquiv i j hji δ hδ).toContinuousLinearEquiv.continuous
    exact continuous_const.add h
  have hzero : (0 : Space d) ∈ f ⁻¹' U := by simpa [f] using ha
  obtain ⟨R, hR, hbox⟩ := exists_coordinate_box_subset_of_isOpen (hU.preimage hf) hzero
  refine ⟨R, hR, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  apply hbox z
  simpa using hz

/-- For a fixed thickness, one almost-sure event provides a local prism
estimate around every point of an open intensity domain. -/
theorem poisson_ae_local_open_prism_baseline {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (hU : IsOpen U)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ x ∈ U, ∃ (a : Space d) (R : ℝ),
      0 < R ∧ openPrism i j a δ R ⊆ U ∧ x ∈ openPrism i j a δ (R / 512) ∧
      ∀ᶠ n in atTop, ∀ k : ℕ, (X n ω).Finite →
        (∀ z ∈ X n ω ∩ openPrism i j a δ R,
          (k : ℝ) ≤ heightReal linfNorm (X n ω) z) →
        ∀ y : Space d, (∀ l, |y l| ≤ R / 256) →
          ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) +
            c * R * δ ^ (1 / (d : ℝ)) ≤
            rescaledHeight linfNorm n (X n ω) (a + prismLinear i j δ y) := by
  classical
  have hex : ∀ a : U, ∃ R : ℝ, 0 < R ∧ openPrism i j a.1 δ R ⊆ U :=
    fun a => exists_openPrism_subset_of_isOpen i j hji δ (ne_of_gt hδ) hU a.2
  choose R hR hsub using hex
  have hcover : U ⊆ ⋃ a : U, openPrism i j a.1 δ (R a / 512) := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    have hh : ∀ k : Fin d, |(0 : Space d) k| < R ⟨x, hx⟩ / 512 := by
      intro k
      simpa using (div_pos (hR ⟨x, hx⟩) (by norm_num : (0 : ℝ) < 512))
    simpa using (mem_openPrism i j x δ (R ⟨x, hx⟩ / 512) hh)
  obtain ⟨S, hS, hcoverS⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    (fun a : U => openPrism i j a.1 δ (R a / 512))
    (fun a => isOpen_openPrism i j hji a.1 δ (R a / 512) (ne_of_gt hδ)) hcover
  letI : Countable S := hS.to_subtype
  obtain ⟨c, hc, he⟩ := poisson_ae_countable_open_prism_baseline i j hji X
    (fun a : S => a.1.1) (fun _ => δ) (fun a => R a.1)
    (fun _ => hδ) (fun _ => hδ1) (fun a => hR a.1) (fun a => hsub a.1) hX
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with ω hω x hx
  have hx' := hcoverS hx
  simp only [mem_iUnion] at hx'
  obtain ⟨a, ha, hxa⟩ := hx'
  exact ⟨a.1, R a, hR a, hsub a, hxa, hω ⟨a, ha⟩⟩

end ParetoPeeling.HigherDim
