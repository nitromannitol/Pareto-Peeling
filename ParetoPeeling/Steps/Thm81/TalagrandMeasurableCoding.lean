import ParetoPeeling.Steps.Thm81.TalagrandCountableGenerators

/-! # Coding a measurable product event

A single measurable product event can be represented as the inverse image of
a measurable event under countable Boolean coordinate codes.
-/

open Set MeasurableSpace
open scoped MeasureTheory

namespace ParetoPeeling.HigherDim

/-- A measurable product event factors through countably many Boolean tests
on each coordinate. -/
theorem exists_countable_boolean_coordinate_coding
    {ι : Type} {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (A : Set (∀ i, α i)) (hA : MeasurableSet A) :
    ∃ (κ : Type) (_ : Countable κ) (f : ∀ i, α i → (κ → Bool))
      (B : Set (ι → κ → Bool)),
      (∀ i, Measurable (f i)) ∧ MeasurableSet B ∧
        (fun x i => f i (x i)) ⁻¹' B = A := by
  classical
  let C : Set (Set (∀ i, α i)) :=
    {B | ∃ (i : ι) (S : Set (α i)), MeasurableSet S ∧ Function.eval i ⁻¹' S = B}
  have hgen : MeasurableSet[generateFrom C] A := by
    change MeasurableSet[MeasurableSpace.pi] A at hA
    rw [MeasurableSpace.pi_eq_generateFrom_projections] at hA
    exact hA
  obtain ⟨D, hDC, hD, hAm⟩ := exists_countable_subfamily_generating C A hgen
  letI : Countable D := hD.to_subtype
  have hex (d : D) : ∃ (i : ι) (S : Set (α i)),
      MeasurableSet S ∧ Function.eval i ⁻¹' S = (d : Set (∀ i, α i)) := hDC d.property
  choose j T hTm hTe using hex
  let S : D → ∀ i, Set (α i) := fun d => Function.update (fun _ => ∅) (j d) (T d)
  have hSm (d : D) (i : ι) : MeasurableSet (S d i) := by
    by_cases h : i = j d
    · subst i
      simpa [S] using hTm d
    · simp [S, Function.update_of_ne h]
  let f : ∀ i, α i → D → Bool := fun i x d => decide (x ∈ S d i)
  have hfm (i : ι) : Measurable (f i) := by
    apply measurable_pi_iff.mpr
    intro d
    apply measurable_to_bool
    convert hSm d i using 1
    ext x
    simp [f]
  have hcomap : MeasurableSet[MeasurableSpace.comap (fun x i => f i (x i)) inferInstance] A := by
    apply generateFrom_le (s := D) ?_ A hAm
    intro t ht
    let d : D := ⟨t, ht⟩
    let U : Set (ι → D → Bool) := {z | z (j d) d = true}
    have hUm : MeasurableSet U := by
      exact (measurableSet_singleton true).preimage
        ((measurable_pi_apply d).comp (measurable_pi_apply (j d)))
    refine measurableSet_comap.mpr ⟨U, hUm, ?_⟩
    ext x
    change decide (x (j d) ∈ S d (j d)) = true ↔ x ∈ t
    simp only [decide_eq_true_eq, S, Function.update_self]
    exact Set.ext_iff.mp (hTe d) x
  obtain ⟨B, hBm, hBA⟩ := measurableSet_comap.mp hcomap
  exact ⟨D, hD.to_subtype, f, B, hfm, hBm, hBA⟩

end ParetoPeeling.HigherDim
