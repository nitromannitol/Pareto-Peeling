import ParetoPeeling.Steps.Sec3.HammersleyCoupledRayFamily

/-! # Sink counts for the coupled Hammersley cloud

The full and shared sink strips yield measurable ordered count sequences
with their Poisson laws.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The coupled planar cloud gives ordered sink-count sequences with exact
Poisson laws; their difference counts the removed sinks almost surely. -/
theorem IsPoissonPointProcess.exists_coupledSinkCountFamily
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∃ Sγ Sδ : ℕ → Ω → ℕ, (∀ n, Measurable (Sγ n)) ∧ (∀ n, Measurable (Sδ n)) ∧
      (∀ n, P.map (Sγ n) =
        poissonMeasure ⟨(1 / γ) * ((n : ℝ) + 1), mul_nonneg (one_div_nonneg.mpr hγ.le) (by positivity)⟩) ∧
      (∀ n, P.map (Sδ n) =
        poissonMeasure ⟨(1 / δ) * ((n : ℝ) + 1),
          mul_nonneg (one_div_nonneg.mpr (hγ.trans_le hγδ).le) (by positivity)⟩) ∧
      (∀ n ω, Sδ n ω ≤ Sγ n ω) ∧
      ∀ n, ∀ᵐ ω ∂P, Sγ n ω - Sδ n ω =
        (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  let Sγ : ℕ → Ω → ℕ := fun n ω => (Z ω ∩ hammersleyAllSinkStrip γ ((n : ℝ) + 1)).encard.toNat
  let Sδ₀ : ℕ → Ω → ℕ := fun n ω => (Z ω ∩ hammersleySharedSinkStrip δ ((n : ℝ) + 1)).encard.toNat
  let Sδ : ℕ → Ω → ℕ := fun n ω => min (Sδ₀ n ω) (Sγ n ω)
  have hmγ (n : ℕ) : Measurable (Sγ n) := by
    have hB : MeasurableSet (hammersleyAllSinkStrip γ ((n : ℝ) + 1)) :=
      measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    have hfin : (volume : Measure Plane) (hammersleyAllSinkStrip γ ((n : ℝ) + 1)) < ∞ := by
      rw [hammersleyAllSinkStrip, volume_planarCoordinateSet_Ioc]
      finiteness
    exact Measurable.of_discrete.comp (hZ.measurable_encard_inter _ hB hfin)
  have hmδ₀ (n : ℕ) : Measurable (Sδ₀ n) := by
    have hB : MeasurableSet (hammersleySharedSinkStrip δ ((n : ℝ) + 1)) :=
      measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    have hfin : (volume : Measure Plane) (hammersleySharedSinkStrip δ ((n : ℝ) + 1)) < ∞ := by
      rw [hammersleySharedSinkStrip, volume_planarCoordinateSet_Ioc]
      finiteness
    exact Measurable.of_discrete.comp (hZ.measurable_encard_inter _ hB hfin)
  have hmδ (n : ℕ) : Measurable (Sδ n) := (hmδ₀ n).min (hmγ n)
  have hle (n : ℕ) : ∀ᵐ ω ∂P, Sδ₀ n ω ≤ Sγ n ω :=
    hZ.ae_sharedSinkCount_le_all γ δ ((n : ℝ) + 1) hγ hγδ
  have heq (n : ℕ) : Sδ n =ᵐ[P] Sδ₀ n := by
    filter_upwards [hle n] with ω hω
    exact min_eq_left hω
  refine ⟨Sγ, Sδ, hmγ, hmδ, ?_, ?_, ?_, ?_⟩
  · intro n
    have h := (hZ.hasLaw_allSinkStrip γ ((n : ℝ) + 1) hγ (by positivity)).map_eq
    change P.map (Sγ n) = _ at h
    convert h using 1
    congr 1
    apply NNReal.eq
    ring
  · intro n
    rw [Measure.map_congr (heq n)]
    have h := (hZ.hasLaw_sharedSinkStrip δ ((n : ℝ) + 1) hδ (by positivity)).map_eq
    change P.map (Sδ₀ n) = _ at h
    convert h using 1
    congr 1
    apply NNReal.eq
    ring
  · intro n ω
    exact min_le_right _ _
  · intro n
    have hB : MeasurableSet (hammersleyAllSinkStrip γ ((n : ℝ) + 1)) :=
      measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    have hfin : (volume : Measure Plane) (hammersleyAllSinkStrip γ ((n : ℝ) + 1)) < ∞ := by
      rw [hammersleyAllSinkStrip, volume_planarCoordinateSet_Ioc]
      finiteness
    filter_upwards [heq n, hZ.ae_finite_inter hB hfin] with ω hω hfinite
    rw [hω]
    exact (hammersleyRemovedSinkCount_eq_sub (Z ω) γ δ ((n : ℝ) + 1) hγ hγδ hfinite).symm

end ParetoPeeling
