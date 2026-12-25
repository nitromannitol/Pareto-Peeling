import ParetoPeeling.Steps.Sec3.FiniteConfigurationLawExt

/-! # Disjoint cells for finite configuration counts

A finite family of measurable sets has disjoint Boolean cells. Counts on the
original sets are finite sums of counts on those cells.
-/

open Set MeasureTheory
namespace ParetoPeeling

open Classical in
/-- The membership pattern of a point in a finite family of sets. -/
noncomputable def finiteCountSignature {α : Type*} {k : ℕ} (B : Fin k → Set α) (x : α) : Fin k → Bool :=
  fun i => decide (x ∈ B i)

/-- The cell consisting of points with a prescribed membership pattern. -/
def finiteCountCell {α : Type*} {k : ℕ} (B : Fin k → Set α) (σ : Fin k → Bool) : Set α :=
  {x | finiteCountSignature B x = σ}

/-- A finite membership pattern is measurable. -/
theorem measurable_finiteCountSignature {α : Type*} [MeasurableSpace α] {k : ℕ}
    (B : Fin k → Set α) (hB : ∀ i, MeasurableSet (B i)) : Measurable (finiteCountSignature B) := by
  classical
  apply measurable_pi_lambda
  intro i
  have h : Measurable (fun x => if x ∈ B i then true else false) :=
    Measurable.ite (hB i) measurable_const measurable_const
  convert h using 1
  funext x
  by_cases hx : x ∈ B i <;> simp [finiteCountSignature, hx]

/-- Boolean cells of measurable sets are measurable. -/
theorem measurableSet_finiteCountCell {α : Type*} [MeasurableSpace α] {k : ℕ}
    (B : Fin k → Set α) (hB : ∀ i, MeasurableSet (B i)) (σ : Fin k → Bool) :
    MeasurableSet (finiteCountCell B σ) :=
  (measurable_finiteCountSignature B hB) (measurableSet_singleton σ)

/-- Distinct Boolean cells are disjoint. -/
theorem pairwise_disjoint_finiteCountCell {α : Type*} {k : ℕ} (B : Fin k → Set α) :
    Pairwise (Function.onFun Disjoint (finiteCountCell B)) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hστ (hx.symm.trans hy)

/-- The count on an original set is the sum of the counts on cells whose
corresponding Boolean coordinate is true. -/
theorem FinitePointConfiguration.count_eq_sum_finiteCountCells {α : Type*} {k : ℕ}
    (A : FinitePointConfiguration α) (B : Fin k → Set α) (i : Fin k) :
    A.count (B i) = ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ i = true),
      A.count (finiteCountCell B σ) := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter A.points
    (Finset.univ.filter (fun σ : Fin k → Bool => σ i = true)) (finiteCountSignature B)
  have hleft (σ : Fin k → Bool) :
      (A.points.filter (fun x => finiteCountSignature B x = σ)).card = A.count (finiteCountCell B σ) := by
    simp only [FinitePointConfiguration.count, finiteCountCell, Set.mem_setOf_eq]
  have hright : (A.points.filter (fun x => finiteCountSignature B x ∈
      Finset.univ.filter (fun σ : Fin k → Bool => σ i = true))).card = A.count (B i) := by
    unfold FinitePointConfiguration.count
    congr 1
    ext x
    simp [finiteCountSignature]
  simp only [hleft, hright] at h
  exact h.symm

/-- Equality of the finite Boolean-cell count laws implies equality of
finite-configuration probability laws. -/
theorem FinitePointConfiguration.measure_ext_of_cellCountVectors {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (FinitePointConfiguration α)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (B : Fin k → Set α), (∀ i, MeasurableSet (B i)) →
      μ.map (fun (A : FinitePointConfiguration α) (σ : Fin k → Bool) => A.count (finiteCountCell B σ)) =
        ν.map (fun (A : FinitePointConfiguration α) (σ : Fin k → Bool) => A.count (finiteCountCell B σ))) : μ = ν := by
  classical
  apply measure_ext_of_countVectors μ ν
  intro k B hB
  let G : FinitePointConfiguration α → ((Fin k → Bool) → ℕ) :=
    fun A σ => A.count (finiteCountCell B σ)
  let R : ((Fin k → Bool) → ℕ) → (Fin k → ℕ) := fun u i =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ i = true), u σ
  have hG : Measurable G := measurable_pi_lambda _ fun σ =>
    measurable_count (measurableSet_finiteCountCell B hB σ)
  have hR : Measurable R := measurable_pi_lambda _ fun i =>
    Finset.measurable_sum _ fun σ _ => measurable_pi_apply σ
  have heq : (fun A i => A.count (B i)) = R ∘ G := by
    funext A i
    exact (count_eq_sum_finiteCountCells A B i)
  rw [heq, ← Measure.map_map hR hG, h k B hB, Measure.map_map hR hG]

/-- Finite-configuration laws agree if their Boolean-cell counts are
independent and have matching one-dimensional laws. -/
theorem FinitePointConfiguration.measure_ext_of_independentCellCounts
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (FinitePointConfiguration α)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ (k : ℕ) (B : Fin k → Set α), (∀ i, MeasurableSet (B i)) →
      ProbabilityTheory.iIndepFun (fun σ A => A.count (finiteCountCell B σ)) μ)
    (hν : ∀ (k : ℕ) (B : Fin k → Set α), (∀ i, MeasurableSet (B i)) →
      ProbabilityTheory.iIndepFun (fun σ A => A.count (finiteCountCell B σ)) ν)
    (hlaw : ∀ (k : ℕ) (B : Fin k → Set α), (∀ i, MeasurableSet (B i)) → ∀ σ,
      μ.map (fun A => A.count (finiteCountCell B σ)) =
        ν.map (fun A => A.count (finiteCountCell B σ))) : μ = ν := by
  classical
  apply measure_ext_of_cellCountVectors μ ν
  intro k B hB
  have hm (σ : Fin k → Bool) : Measurable (fun A : FinitePointConfiguration α =>
      A.count (finiteCountCell B σ)) := measurable_count (measurableSet_finiteCountCell B hB σ)
  have hmapμ := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun σ => (hm σ).aemeasurable)).mp (hμ k B hB)
  have hmapν := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun σ => (hm σ).aemeasurable)).mp (hν k B hB)
  rw [hmapμ, hmapν]
  congr 1
  funext σ
  exact hlaw k B hB σ

end ParetoPeeling
