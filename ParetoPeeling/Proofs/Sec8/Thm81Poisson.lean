import ParetoPeeling.Proofs.Sec1.Realization
import ParetoPeeling.Steps.Sec8.Thm81
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Transporting finite Poisson point processes to three dimensions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ParetoPeeling.Thm81

/-- A Borel isomorphism transports planar finite Poisson processes to ℝ³. -/
theorem poissonProcess3_of_measurableEquiv (e : Plane ≃ᵐ Space3)
    (μ : Measure Space3) [IsFiniteMeasure μ] (hna : ∀ x : Space3, μ {x} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Set Space3), HigherDim.IsPoissonPointProcess P X μ := by
  let ν : Measure Plane := μ.map e.symm
  letI : IsFiniteMeasure ν := μ.isFiniteMeasure_map e.symm
  have hνna : ∀ x : Plane, ν {x} = 0 := by
    intro x
    rw [show ν = μ.map e.symm from rfl, Measure.map_apply e.symm.measurable (measurableSet_singleton x)]
    have heq : e.symm ⁻¹' ({x} : Set Plane) = {e x} := by
      ext z
      exact e.toEquiv.symm_apply_eq
    rw [heq, hna]
  obtain ⟨Ω, m, P, hP, X, hX⟩ := poissonExistence ν inferInstance hνna
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hP
  have hν (B : Set Space3) (hB : MeasurableSet B) : ν (e ⁻¹' B) = μ B := by
    rw [show ν = μ.map e.symm from rfl, Measure.map_apply e.symm.measurable (hB.preimage e.measurable)]
    congr 1
    ext z
    simp
  have hcount (B : Set Space3) (ω : Ω) :
      ((e '' X ω) ∩ B).encard = (X ω ∩ e ⁻¹' B).encard := by
    rw [← Set.image_inter_preimage, e.injective.encard_image]
  refine ⟨Ω, m, P, hP, fun ω => e '' X ω, ?_⟩
  constructor
  · intro B hB hfin
    simpa only [hcount] using hX.measurable_encard_inter (e ⁻¹' B) (hB.preimage e.measurable)
      (by rwa [hν B hB])
  · intro B hB hfin
    simpa only [hcount, hν B hB] using hX.hasLaw_encard_inter (e ⁻¹' B)
      (hB.preimage e.measurable) (by rwa [hν B hB])
  · intro k B hB hfin hdisj
    simpa only [hcount] using hX.iIndepFun_encard_inter k (fun i => e ⁻¹' B i)
      (fun i => (hB i).preimage e.measurable) (fun i => by simpa only [hν (B i) (hB i)] using hfin i)
      (fun i j hij => (hdisj hij).preimage e)

/-- Every finite non-atomic measure on ℝ³ has a Poisson point process. -/
theorem poissonProcess3_exists (μ : Measure Space3) [IsFiniteMeasure μ]
    (hna : ∀ x : Space3, μ {x} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Set Space3), HigherDim.IsPoissonPointProcess P X μ := by
  have hplane : ¬ Countable Plane := by
    intro h
    letI : Countable Plane := h
    let f : ℝ → Plane := fun x => WithLp.toLp 2 ![x, 0]
    have hf : Function.Injective f := by
      intro x y hxy
      have h0 := congrArg (fun z : Plane => z 0) hxy
      simpa [f] using h0
    exact (not_countable (α := ℝ)) hf.countable
  have hspace : ¬ Countable Space3 := by
    intro h
    letI : Countable Space3 := h
    let f : ℝ → Space3 := fun x => WithLp.toLp 2 ![x, 0, 0]
    have hf : Function.Injective f := by
      intro x y hxy
      have h0 := congrArg (fun z : Space3 => z 0) hxy
      simpa [f] using h0
    exact (not_countable (α := ℝ)) hf.countable
  exact poissonProcess3_of_measurableEquiv
    (PolishSpace.measurableEquivOfNotCountable hplane hspace) μ hna

/-- Bounded sets support finite-intensity Poisson point processes in ℝ³. -/
theorem poissonProcess3_exists_of_bounded (U : Set Space3) (hU : Bornology.IsBounded U)
    (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Set Space3),
        HigherDim.IsPoissonPointProcess P X (HigherDim.poissonIntensity U n) := by
  haveI : IsFiniteMeasure (HigherDim.poissonIntensity U n) := ⟨by
    rw [HigherDim.poissonIntensity, withDensity_const, Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.measure_lt_top⟩
  apply poissonProcess3_exists
  intro x
  exact withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x))

/-- A Poisson process has almost surely finitely many points in a set of finite mean. -/
theorem poisson3_ae_finite_inter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Space3} {μ : Measure Space3}
    (hX : HigherDim.IsPoissonPointProcess P X μ) {B : Set Space3}
    (hB : MeasurableSet B) (hμB : μ B < ∞) : ∀ᵐ ω ∂P, (X ω ∩ B).Finite := by
  have hlaw := hX.hasLaw_encard_inter B hB hμB
  have h0 : P {ω | (X ω ∩ B).encard = ⊤} = 0 := by
    rw [hlaw.measure_eq (p := fun n : ℕ∞ => n = ⊤) (MeasurableSet.of_discrete),
      Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    convert measure_empty (μ := poissonMeasure (μ B).toNNReal)
    ext n
    simp
  rw [ae_iff]
  simpa [Set.encard_eq_top_iff] using h0

/-- A finite-mean Poisson process in ℝ³ has finite samples almost surely. -/
theorem poisson3_ae_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Space3} {μ : Measure Space3} [IsFiniteMeasure μ]
    (hX : HigherDim.IsPoissonPointProcess P X μ) : ∀ᵐ ω ∂P, (X ω).Finite := by
  simpa using poisson3_ae_finite_inter hX MeasurableSet.univ (measure_lt_top μ Set.univ)

/-- The void probability for a finite-mean count in ℝ³. -/
theorem poisson3_measure_inter_eq_empty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Space3} {μ : Measure Space3}
    (hX : HigherDim.IsPoissonPointProcess P X μ) {B : Set Space3}
    (hB : MeasurableSet B) (hμB : μ B < ∞) :
    P {ω | X ω ∩ B = ∅} = ENNReal.ofReal (Real.exp (-(μ B).toReal)) := by
  have hlaw := hX.hasLaw_encard_inter B hB hμB
  have hset : {ω | X ω ∩ B = ∅} = {ω | (X ω ∩ B).encard = 0} := by
    ext ω; simp [Set.encard_eq_zero]
  rw [hset, hlaw.measure_eq (p := fun n : ℕ∞ => n = 0) (MeasurableSet.of_discrete),
    Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {n : ℕ∞ | n = 0} = {0} := by
    ext n; simp
  rw [hpre, poissonMeasure_singleton]
  simp [ENNReal.coe_toNNReal_eq_toReal]

end ParetoPeeling.Thm81
