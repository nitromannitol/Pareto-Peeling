import ParetoPeeling.Steps.Sec3.FinitePointConfiguration
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! # Measurable finite-configuration representatives

An almost surely finite random set has a measurable finite-configuration
representative when all of its counts agree on one full-measure event with
measurable count variables.
-/

open Set MeasureTheory Filter
namespace ParetoPeeling

/-- A finite set's configuration count is the natural cardinality of its
intersection with the counted set. -/
theorem FinitePointConfiguration.count_toFinset {α : Type*}
    (X B : Set α) (hX : X.Finite) :
    (FinitePointConfiguration.mk hX.toFinset).count B = (X ∩ B).encard.toNat := by
  classical
  have hset : ((hX.toFinset.filter (fun x => x ∈ B) : Finset α) : Set α) = X ∩ B := by
    ext x
    simp
  rw [← hset, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_coe]
  rfl

/-- A random finite set with jointly valid measurable count representatives
admits a measurable finite-configuration version. -/
theorem exists_measurable_finiteConfiguration_of_count_representation
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω)
    (X : Ω → Set α) (N : Set α → Ω → ℕ∞)
    (hN : ∀ B, MeasurableSet B → Measurable (N B))
    (hgood : ∀ᵐ ω ∂P, (X ω).Finite ∧ ∀ B, MeasurableSet B → (X ω ∩ B).encard = N B ω) :
    ∃ F : Ω → FinitePointConfiguration α, Measurable F ∧
      ∀ᵐ ω ∂P, ((F ω).points : Set α) = X ω := by
  classical
  let G : Set Ω := {ω | (X ω).Finite ∧ ∀ B, MeasurableSet B → (X ω ∩ B).encard = N B ω}
  have hnull : P Gᶜ = 0 := by
    apply ae_iff.mp
    exact hgood
  obtain ⟨bad, hbad, hbadm, hbad0⟩ := exists_measurable_superset_of_null hnull
  let F : Ω → FinitePointConfiguration α := fun ω =>
    if ω ∈ bad then ⟨∅⟩ else ⟨if h : (X ω).Finite then h.toFinset else ∅⟩
  have hgood' (ω : Ω) (hω : ω ∉ bad) : ω ∈ G := by
    by_contra h
    exact hω (hbad h)
  have hcount (B : Set α) (hB : MeasurableSet B) :
      (fun ω => (F ω).count B) = fun ω => if ω ∈ bad then 0 else (N B ω).toNat := by
    funext ω
    by_cases hω : ω ∈ bad
    · simp [F, hω, FinitePointConfiguration.count]
    · have hg := hgood' ω hω
      simp only [F, hω, if_false, dif_pos hg.1]
      rw [FinitePointConfiguration.count_toFinset, hg.2 B hB]
  have hFm : Measurable F := by
    apply FinitePointConfiguration.measurable_iff.mpr
    intro B hB
    rw [hcount B hB]
    exact Measurable.ite hbadm measurable_const (Measurable.of_discrete.comp (hN B hB))
  refine ⟨F, hFm, ?_⟩
  have hae : ∀ᵐ ω ∂P, ω ∉ bad := (measure_eq_zero_iff_ae_notMem).mp hbad0
  filter_upwards [hae] with ω hω
  have hg := hgood' ω hω
  simp only [F, hω, if_false, dif_pos hg.1, Set.Finite.coe_toFinset]

end ParetoPeeling
