import ParetoPeeling.Steps.Thm81.PrismUniformGeometry

/-! Dense centers and fixed radii for simultaneous prism estimates. -/

open Set Filter MeasureTheory ProbabilityTheory Topology

namespace ParetoPeeling.HigherDim

/-- Membership of a centered prism is symmetric in its center and point. -/
theorem mem_openPrism_comm {d : ℕ} (i j : Fin d) (δ R : ℝ) (a x : Space d) :
    x ∈ openPrism i j a δ R ↔ a ∈ openPrism i j x δ R := by
  suffices h : ∀ a x : Space d, x ∈ openPrism i j a δ R → a ∈ openPrism i j x δ R from
    ⟨h a x, h x a⟩
  intro a x hx
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨-z, ?_, ?_⟩
  · intro k
    simpa using hz k
  · simp

/-- A prism whose center lies within one radius of a point is contained in
its double-radius coordinate box. -/
theorem openPrism_subset_double_box {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (a x : Space d) {δ R : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha : ∀ k, |(a - x) k| < R) :
    openPrism i j a δ R ⊆ {y | ∀ k, |(y - x) k| < 2 * R} := by
  intro y hy k
  have hp := openPrism_subset_coordinate_box i j hji a hδ hδ1 hy k
  have hab := abs_add_le ((y - a) k) ((a - x) k)
  have heq : (y - a) k + (a - x) k = (y - x) k := by simp
  rw [heq] at hab
  linarith [ha k]

/-- Dense centers permit a prescribed countable radius to be used for each
thickness at any point whose double-radius box lies in the domain. -/
theorem poisson_ae_dense_prism_baseline {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {ι κ : Type*} [Countable ι] [Countable κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d)) {U : Set (Space d)}
    (δ : ι → ℝ) (R : κ → ℝ) (hδ : ∀ t, 0 < δ t) (hδ1 : ∀ t, δ t ≤ 1)
    (hR : ∀ r, 0 < R r)
    (hX : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ t r x,
      (∀ z : Space d, (∀ k, |(z - x) k| < 2 * R r) → z ∈ U) →
      ∃ a : Space d, openPrism i j a (δ t) (R r) ⊆ U ∧
        x ∈ openPrism i j a (δ t) (R r / 512) ∧
        ∀ᶠ n in atTop, ∀ k : ℕ, (X n ω).Finite →
          (∀ z ∈ X n ω ∩ openPrism i j a (δ t) (R r),
            (k : ℝ) ≤ heightReal linfNorm (X n ω) z) →
          ∀ y : Space d, (∀ l, |y l| ≤ R r / 256) →
            ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) +
              c * R r * (δ t) ^ (1 / (d : ℝ)) ≤
              rescaledHeight linfNorm n (X n ω) (a + prismLinear i j (δ t) y) := by
  classical
  let f : ℕ → Space d := TopologicalSpace.denseSeq (Space d)
  have hf : DenseRange f := TopologicalSpace.denseRange_denseSeq (Space d)
  let T := {p : ι × κ × ℕ // openPrism i j (f p.2.2) (δ p.1) (R p.2.1) ⊆ U}
  obtain ⟨c, hc, he⟩ := poisson_ae_countable_open_prism_baseline i j hji X
    (fun p : T => f p.1.2.2) (fun p => δ p.1.1) (fun p => R p.1.2.1)
    (fun p => hδ p.1.1) (fun p => hδ1 p.1.1) (fun p => hR p.1.2.1)
    (fun p => p.2) hX
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with ω hω t r x hbox
  have hr : 0 < R r / 512 := div_pos (hR r) (by norm_num)
  have hx : x ∈ openPrism i j x (δ t) (R r / 512) := by
    have hz : ∀ k : Fin d, |(0 : Space d) k| < R r / 512 := by
      intro k
      simpa using hr
    simpa using (mem_openPrism i j x (δ t) (R r / 512) hz)
  obtain ⟨m, hax⟩ := hf.exists_mem_open
    (isOpen_openPrism i j hji x (δ t) (R r / 512) (ne_of_gt (hδ t))) ⟨x, hx⟩
  have haR : ∀ k, |(f m - x) k| < R r := by
    intro k
    have hh := openPrism_subset_coordinate_box i j hji x (hδ t).le (hδ1 t) hax k
    linarith [hR r]
  have hsub : openPrism i j (f m) (δ t) (R r) ⊆ U := by
    intro y hy
    exact hbox y (openPrism_subset_double_box i j hji (f m) x (hδ t).le (hδ1 t) haR hy)
  refine ⟨f m, hsub, (mem_openPrism_comm i j (δ t) (R r / 512) x (f m)).mp hax, ?_⟩
  exact hω ⟨⟨t, r, m⟩, hsub⟩

end ParetoPeeling.HigherDim
