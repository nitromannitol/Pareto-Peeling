import ParetoPeeling.Steps.Sec3.FiniteConfigurationEmbedding
import ParetoPeeling.Steps.Sec3.FinitePointMembership

/-! # Enumerating finite planar configurations

A measurable real encoding and successive removals give a measurable
sequence listing each point of a finite planar configuration.
-/

open Set MeasureTheory ProbabilityTheory Filter
namespace ParetoPeeling

/-- A sink removes exactly one point unless the configuration is empty. -/
theorem FinitePointConfiguration.sink_card (A : FinitePointConfiguration ℝ) :
    A.sink.points.card = A.points.card - 1 := by
  classical
  by_cases hA : A.points.Nonempty
  · have hm := Finset.min'_mem A.points hA
    change (hammersleySink A.points).card = _
    simp [hammersleySink, hA, hm]
  · have he : A.points = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change (hammersleySink A.points).card = _
    simp [he, hammersleySink]

/-- After `n` sink operations the remaining cardinality is reduced by `n`. -/
theorem FinitePointConfiguration.sink_iterate_card (A : FinitePointConfiguration ℝ) (n : ℕ) :
    ((FinitePointConfiguration.sink^[n]) A).points.card = A.points.card - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', FinitePointConfiguration.sink_card, ih]
    omega

/-- The point exposed after `i` removals in the measurable real encoding. -/
noncomputable def FinitePointConfiguration.planarPointAt (A : FinitePointConfiguration Plane) (i : ℕ) : Plane :=
  planeRealEncoding.symm (((FinitePointConfiguration.sink^[i]) A.encodePlane).first)

/-- Each enumerated planar point is measurable as a function of the configuration. -/
theorem FinitePointConfiguration.measurable_planarPointAt (i : ℕ) :
    Measurable (fun A : FinitePointConfiguration Plane => A.planarPointAt i) :=
  planeRealEncoding.symm.measurable.comp (FinitePointConfiguration.measurable_first.comp
    ((FinitePointConfiguration.measurable_sink.iterate i).comp FinitePointConfiguration.measurable_encodePlane))

/-- Encoding preserves the number of points. -/
theorem FinitePointConfiguration.encodePlane_card (A : FinitePointConfiguration Plane) :
    A.encodePlane.points.card = A.points.card := by
  simp [FinitePointConfiguration.encodePlane, FinitePointConfiguration.mapEmbedding]

/-- A planar point occurring before the configuration cardinality belongs to
the original configuration. -/
theorem FinitePointConfiguration.planarPointAt_mem (A : FinitePointConfiguration Plane) {i : ℕ}
    (hi : i < A.points.card) : A.planarPointAt i ∈ A.points := by
  classical
  let B := (FinitePointConfiguration.sink^[i]) A.encodePlane
  have hcard : 0 < B.points.card := by
    rw [show B = (FinitePointConfiguration.sink^[i]) A.encodePlane from rfl,
      FinitePointConfiguration.sink_iterate_card, A.encodePlane_card]
    omega
  have hB : B.points.Nonempty := Finset.card_pos.mp hcard
  have hmem : B.first ∈ B.points := by simp [FinitePointConfiguration.first, hB, Finset.min'_mem]
  have hmem' := FinitePointConfiguration.sink_iterate_subset A.encodePlane i hmem
  change planeRealEncoding.symm B.first ∈ A.points
  simpa [FinitePointConfiguration.encodePlane, FinitePointConfiguration.mapEmbedding] using hmem'

/-- Every point in a finite planar configuration appears before its
cardinality in the enumeration. -/
theorem FinitePointConfiguration.exists_planarPointAt (A : FinitePointConfiguration Plane)
    (x : Plane) (hx : x ∈ A.points) : ∃ i < A.points.card, A.planarPointAt i = x := by
  classical
  have hm : planeRealEncoding x ∈ A.encodePlane.points := by
    simp [FinitePointConfiguration.encodePlane, FinitePointConfiguration.mapEmbedding, hx]
  obtain ⟨i, hi, he⟩ := FinitePointConfiguration.exists_sink_iterate_first A.encodePlane (planeRealEncoding x) hm
  have hipos : 0 < ((FinitePointConfiguration.sink^[i]) A.encodePlane).points.card := Finset.card_pos.mpr hi
  rw [FinitePointConfiguration.sink_iterate_card, A.encodePlane_card] at hipos
  refine ⟨i, by omega, ?_⟩
  change planeRealEncoding.symm (((FinitePointConfiguration.sink^[i]) A.encodePlane).first) = x
  rw [he, planeRealEncoding.symm_apply_apply]

/-- The enumeration is injective before the configuration cardinality. -/
theorem FinitePointConfiguration.planarPointAt_injective (A : FinitePointConfiguration Plane) :
    Function.Injective (fun i : Fin A.points.card => A.planarPointAt i) := by
  classical
  let f : Fin A.points.card → Plane := fun i => A.planarPointAt i
  have himage : Finset.univ.image f = A.points := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact A.planarPointAt_mem i.isLt
    · intro hx
      obtain ⟨i, hi, he⟩ := A.exists_planarPointAt x hx
      exact ⟨⟨i, hi⟩, he⟩
  have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin A.points.card)).card := by
    rw [himage]
    simp
  have hinj := (Finset.card_image_iff.mp hcard)
  intro i j hij
  exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- The enumeration is jointly measurable in the configuration and index. -/
theorem FinitePointConfiguration.measurable_planarPointAt_pair :
    Measurable (fun p : FinitePointConfiguration Plane × ℕ => p.1.planarPointAt p.2) := by
  apply measurable_from_prod_countable_left
  intro i
  exact FinitePointConfiguration.measurable_planarPointAt i

end ParetoPeeling
