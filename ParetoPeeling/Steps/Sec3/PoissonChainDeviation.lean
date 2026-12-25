import ParetoPeeling.Steps.Sec3.PoissonRealIntensityIntegrability
import ParetoPeeling.Steps.Thm81.ChainShapeComplete

/-! # Poisson chain deviations from their mean asymptotics

Median concentration yields exponential deviations from a prescribed linear
scale whenever the mean is close to that scale.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A linear mean approximation implies exponential concentration at the
same scale for bounded-set Poisson chain heights at arbitrary real intensity. -/
theorem poisson_real_intensity_chain_deviation_of_mean
    (g ε : ℝ) (hg : 0 < g) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X : Ω → Set (Space d))
        (U : Set (Space d)) (t : ℝ),
        IsPoissonPointProcess P X
          (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)) →
        ∀ (D : Set (Space d)), MeasurableSet D → Bornology.IsBounded D →
        ∀ r : Space d → Space d → Prop,
          MeasurableSet {p : Space d × Space d | r p.1 p.2} →
        |(∫ ω, (((X ω ∩ D).chainHeight r).toNat : ℝ) ∂P) - T * g| < ε / 8 * T →
        P.real {ω | ε * T < |(((X ω ∩ D).chainHeight r).toNat : ℝ) - T * g|} ≤
          4 * Real.exp (-((ε ^ 2 / (16 * (2 * (g + ε) + ε))) * T)) := by
  obtain ⟨T₂, hT₂⟩ := natMean_sub_median_le (δ := ε / 8) (C₁ := 2 * (g + ε))
    (by positivity) (by linarith)
  refine ⟨max 1 (max (8 / ε) T₂), ?_, ?_⟩
  · exact lt_of_lt_of_le one_pos (le_max_left _ _)
  intro T hT d _ Ω _ P _ X U t hX D hD hb r hr hmean
  have hTpos : 0 < T := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hT)
  have hT8 : 8 / ε ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT₂' : T₂ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  let Z : Ω → ℕ := fun ω => ((X ω ∩ D).chainHeight r).toNat
  have hZI := poisson_real_intensity_chainHeight_integrable U t hX D hD hb r hr
  have hZae : AEMeasurable Z P := hZI.1
  have hZint : Integrable (fun ω => (Z ω : ℝ)) P := hZI.2
  obtain ⟨m, hm1, hm2⟩ := exists_nat_median P Z
  have hmC : (m : ℝ) ≤ 2 * (g + ε) * T := by
    have h1 := nat_median_le_two_mul_integral Z m hZint hm2
    have h2 := abs_lt.1 hmean
    have hεT : 0 ≤ ε * T := by positivity
    nlinarith
  have hU : ∀ k : ℕ, 1 ≤ k → P.real {ω | m + k ≤ Z ω} ≤
      2 * Real.exp (-((k : ℝ) ^ 2) / (4 * ((m : ℝ) + k))) := by
    intro k hk
    have h := poisson_real_intensity_chain_upper_tail_of_median U t hX D hD hb r hr
      (m + k) m (by omega) (by omega) hm1
    simpa only [Nat.cast_add, add_sub_cancel_left] using h
  have hL : ∀ k : ℕ, 1 ≤ k → k ≤ m → P.real {ω | Z ω + k ≤ m} ≤
      2 * Real.exp (-((k : ℝ) ^ 2) / (4 * (m : ℝ))) := by
    intro k hk hkm
    have h := poisson_real_intensity_chain_lower_tail_of_median U t hX D hD hb r hr
      m (m - k) (by omega) (Nat.sub_le _ _) hm2
    have hevent : {ω | Z ω + k ≤ m} = {ω | Z ω ≤ m - k} := by
      ext ω
      simp only [mem_setOf_eq]
      omega
    rw [hevent]
    rw [Nat.cast_sub hkm] at h
    simpa only [sub_sub_cancel] using h
  have hmm := hT₂ T hT₂' Ω P Z m hZae (by linarith [hmC]) hU hL
  exact deviation_of_tails m hε hg hTpos hT8 hmean hmm hmC hU hL

end ParetoPeeling.HigherDim
