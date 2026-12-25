import ParetoPeeling.Steps.Thm81.StretchedExponential
import ParetoPeeling.Steps.Thm81.GeneralShellOccupancy
import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! Eventual occupancy of open subsets by Poisson clouds. -/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A finite positive-volume measurable subset of the intensity domain is
occupied eventually almost surely, for any coupling of the clouds. -/
theorem poisson_ae_eventually_occupies {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → Set (Space d)) {U B : Set (Space d)}
    (hB : MeasurableSet B) (hsub : B ⊆ U) (hpos : 0 < volume B)
    (hfin : volume B < ∞)
    (hX : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (X n ω ∩ B).Nonempty := by
  have hc : 0 < (volume B).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  let A : ℕ → Set Ω := fun n => {ω | X n ω ∩ B = ∅}
  have hb : ∀ᶠ n in atTop, P (A n) ≤
      ENNReal.ofReal (Real.exp (-(volume B).toReal * (n : ℝ) ^ (1 : ℝ))) := by
    filter_upwards [hX] with n hn
    have hμfin : poissonIntensity U n B < ∞ := by
      rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
        Measure.restrict_apply hB, inter_eq_left.mpr hsub, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hμ : (poissonIntensity U n B).toReal = (n : ℝ) * (volume B).toReal := by
      rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
        Measure.restrict_apply hB, inter_eq_left.mpr hsub, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    rw [show P (A n) = _ from Thm81.poisson_measure_inter_eq_empty hn hB hμfin, hμ]
    simp [Real.rpow_one, mul_comm]
  filter_upwards [ae_eventually_notMem_of_eventual_stretched_exponential_bound P A hc
    (by norm_num : (0 : ℝ) < 1) hb] with ω hω
  filter_upwards [hω] with n hn
  exact Set.nonempty_iff_ne_empty.mpr hn

/-- On one event, every nonempty open subset of a bounded intensity domain
is eventually occupied. -/
theorem poisson_ae_eventually_occupies_all_open {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → Set (Space d)) {U : Set (Space d)}
    (hbounded : Bornology.IsBounded U)
    (hX : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ B : Set (Space d), IsOpen B → B.Nonempty → B ⊆ U →
      ∀ᶠ n in atTop, (X n ω ∩ B).Nonempty := by
  classical
  let ι := {B : TopologicalSpace.countableBasis (Space d) // B.1 ⊆ U}
  have he : ∀ t : ι, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (X n ω ∩ t.1.1).Nonempty := by
    intro t
    have hopen : IsOpen t.1.1 := TopologicalSpace.isOpen_of_mem_countableBasis t.1.2
    have hne : t.1.1.Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro heq
      have hempty : (∅ : Set (Space d)) ∈ TopologicalSpace.countableBasis (Space d) := by
        simpa [heq] using t.1.2
      exact TopologicalSpace.empty_notMem_countableBasis (Space d) hempty
    exact poisson_ae_eventually_occupies X hopen.measurableSet t.2
      (hopen.measure_pos volume hne) ((measure_mono t.2).trans_lt hbounded.measure_lt_top) hX
  have hae := ae_all_iff.mpr he
  filter_upwards [hae] with ω hω B hB hne hBU
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, hC, hxC, hCB⟩ :=
    (TopologicalSpace.isBasis_countableBasis (Space d)).exists_subset_of_mem_open hx hB
  filter_upwards [hω ⟨⟨C, hC⟩, hCB.trans hBU⟩] with n hn
  obtain ⟨z, hzX, hzC⟩ := hn
  exact ⟨z, hzX, hCB hzC⟩

/-- An occupied open witness region on which a lower test is strictly high
contains sampled points with high rescaled heights eventually. -/
theorem eventually_high_sample_of_lower_test {d : ℕ} (X : ℕ → Set (Space d))
    {B K : Set (Space d)} (hBK : B ⊆ K) (hK : IsCompact K)
    (v ψ : Space d → ℝ)
    (hv : ∀ x ∈ K, (v x : EReal) = lowerHalfRelaxedLimit
      (fun n => rescaledHeight linfNorm n (X n)) x)
    (hψ : Continuous ψ) (hcontact : ∀ x ∈ K, ψ x ≤ v x)
    {h ρ : ℝ} (hρ : 0 < ρ) (hlevel : ∀ x ∈ B, h + 2 * ρ ≤ ψ x)
    (hocc : ∀ᶠ n in atTop, (X n ∩ B).Nonempty) :
    ∀ᶠ n in atTop, ∃ x ∈ X n ∩ B,
      h + ρ < rescaledHeight linfNorm n (X n) x := by
  have htest := eventually_uniform_lower_test hK hv hψ hcontact hρ
  filter_upwards [hocc, htest] with n hn ht
  obtain ⟨x, hxX, hxB⟩ := hn
  refine ⟨x, ⟨hxX, hxB⟩, ?_⟩
  have hh := ht x (hBK hxB)
  have hl := hlevel x hxB
  linarith

end ParetoPeeling.HigherDim
