import ParetoPeeling.Steps.Thm81.PoissonSelectorCounts

/-! Independence of counts in disjoint cell partitions. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Independent Poisson counts indexed by an arbitrary finite type. -/
theorem poisson_iIndepFun_encard_inter_fintype {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : ι → Set (Space d))
    (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, μ (B i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => (X ω ∩ B i).encard) P := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  apply iIndepFun.of_precomp e.surjective
  exact hX.iIndepFun_encard_inter _ (fun j => B (e j))
    (fun j => hB (e j)) (fun j => hfin (e j))
    (fun i j hij => hdisj (e.injective.ne hij))

/-- Splitting each of finitely many disjoint cells into a test set and its
complement preserves joint independence of all the resulting counts. -/
theorem poisson_iIndepFun_split_cell_counts {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (C U : ι → Set (Space d))
    (hC : ∀ i, MeasurableSet (C i)) (hU : ∀ i, MeasurableSet (U i))
    (hfin : ∀ i, μ (C i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint C)) :
    iIndepFun (fun p : ι × Bool => fun ω =>
      (X ω ∩ (if p.2 then C p.1 ∩ U p.1 else C p.1 \ U p.1)).encard) P := by
  classical
  let B : ι × Bool → Set (Space d) := fun p =>
    if p.2 then C p.1 ∩ U p.1 else C p.1 \ U p.1
  have hsub : ∀ p, B p ⊆ C p.1 := by
    rintro ⟨i, b⟩
    cases b <;> simp [B, inter_subset_left]
  apply poisson_iIndepFun_encard_inter_fintype hX B
  · rintro ⟨i, b⟩
    cases b <;> simp [B, (hC i).inter (hU i), (hC i).diff (hU i)]
  · intro p
    exact (measure_mono (hsub p)).trans_lt (hfin p.1)
  · rintro ⟨i, a⟩ ⟨j, b⟩ hne
    by_cases hij : i = j
    · subst j
      cases a <;> cases b <;> simp_all [B, Set.disjoint_left]
    · exact (hdisj hij).mono (hsub _) (hsub _)

end ParetoPeeling.HigherDim
