import ParetoPeeling.Steps.Sec3.HammersleySourcePointProcess
import ParetoPeeling.Steps.Sec3.FiniteConfigurationMeasurableLift

/-! # A measurable finite source configuration

A bounded restriction of the Poisson source process admits a measurable
finite-configuration version with the same particles almost surely.
-/

open Set MeasureTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- Source particles lie on the positive half-line. -/
theorem hammersleyPoissonSources_subset_Ioi (Z : Set Plane) (γ : ℝ) :
    hammersleyPoissonSources Z γ ⊆ Ioi 0 := by
  rintro x ⟨z, ⟨hz, hlo, hhi, hx⟩, rfl⟩
  exact hx

/-- A bounded source restriction has a measurable finite-configuration
version, agreeing with the projected source set almost surely. -/
theorem IsPoissonPointProcess.exists_measurable_sourceConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ) :
    ∃ F : Ω → FinitePointConfiguration ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L := by
  let X : Ω → Set ℝ := fun ω => hammersleyPoissonSources (Z ω) γ ∩ Iic L
  let S : Set Plane := planarCoordinateSet (Ioc (-γ) 0) (Ioc 0 L)
  let C : Set ℝ → Set Plane := fun B => planarCoordinateSet (Ioc (-γ) 0) (B ∩ Ioc 0 L)
  let N : Set ℝ → Ω → ℕ∞ := fun B ω => (Z ω ∩ C B).encard
  have hSfin : (volume : Measure Plane) S < ∞ := by
    rw [show S = planarCoordinateSet (Ioc (-γ) 0) (Ioc 0 L) from rfl,
      volume_planarCoordinateSet_Ioc]
    finiteness
  have hN (B : Set ℝ) (hB : MeasurableSet B) : Measurable (N B) := by
    have hC : MeasurableSet (C B) := measurableSet_planarCoordinateSet measurableSet_Ioc
      (hB.inter measurableSet_Ioc)
    have hsub : C B ⊆ S := by
      intro z hz
      exact ⟨hz.1, hz.2.2⟩
    have hfin : (volume : Measure Plane) (C B) < ∞ := (measure_mono hsub).trans_lt hSfin
    exact hZ.measurable_encard_inter (C B) hC hfin
  have hties := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  have hgood : ∀ᵐ ω ∂P, (X ω).Finite ∧ ∀ B, MeasurableSet B → (X ω ∩ B).encard = N B ω := by
    filter_upwards [poisson_hammersleySources_regular P Z hZ γ, hties] with ω hregular hcoord
    constructor
    · exact hregular.1 L
    · intro B hB
      have hpos : B ∩ Ioc 0 L ⊆ Ioi 0 := fun x hx => hx.2.1
      have hset : X ω ∩ B = hammersleyPoissonSources (Z ω) γ ∩ (B ∩ Ioc 0 L) := by
        ext x
        simp only [X, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨hx, hxL⟩, hxB⟩
          exact ⟨hx, hxB, hammersleyPoissonSources_subset_Ioi (Z ω) γ hx, hxL⟩
        · rintro ⟨hx, hxB, hx0, hxL⟩
          exact ⟨⟨hx, hxL⟩, hxB⟩
      rw [hset]
      exact hammersleyPoissonSources_inter_encard (Z ω) γ hpos
        (fun x hx y hy he => hcoord x hx y hy (Or.inr he))
  exact exists_measurable_finiteConfiguration_of_count_representation P X N hN hgood

end ParetoPeeling
