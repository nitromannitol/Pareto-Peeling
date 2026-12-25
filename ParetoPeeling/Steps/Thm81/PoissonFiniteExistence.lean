import ParetoPeeling.Steps.Thm81.PoissonMapping
import ParetoPeeling.Proofs.Sec1.Realization
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Real.Cardinality

/-! Finite non-atomic Poisson clouds in positive dimension. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A positive-dimensional Euclidean space is uncountable. -/
theorem space_not_countable {d : ℕ} (k : Fin d) : ¬ Countable (Space d) := by
  intro h
  letI := h
  have hinj : Function.Injective (EuclideanSpace.single k : ℝ → Space d) := by
    intro a b hab
    have he := congrArg (fun x : Space d => x k) hab
    simpa using he
  letI : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real (Set.to_countable _)

/-- A plane-valued Poisson cloud may be carried through a Borel isomorphism. -/
theorem poisson_plane_map_measurableEquiv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Plane} {μ : Measure Plane}
    (hX : ParetoPeeling.IsPoissonPointProcess P X μ) (e : Plane ≃ᵐ Space d) :
    IsPoissonPointProcess P (fun ω => e '' X ω) (μ.map e) := by
  have hvol (B : Set (Space d)) (hB : MeasurableSet B) :
      μ (e ⁻¹' B) = μ.map e B := (Measure.map_apply e.measurable hB).symm
  have hcount (B : Set (Space d)) (ω : Ω) :
      (e '' X ω ∩ B).encard = (X ω ∩ e ⁻¹' B).encard := by
    rw [← Set.image_inter_preimage, e.injective.encard_image]
  constructor
  · intro B hB hfin
    simpa only [hcount] using hX.measurable_encard_inter (e ⁻¹' B) (hB.preimage e.measurable)
      (by rwa [hvol B hB])
  · intro B hB hfin
    simpa only [hcount, hvol B hB] using hX.hasLaw_encard_inter (e ⁻¹' B)
      (hB.preimage e.measurable) (by rwa [hvol B hB])
  · intro n B hB hfin hdisj
    simpa only [hcount] using hX.iIndepFun_encard_inter n (fun i => e ⁻¹' B i)
      (fun i => (hB i).preimage e.measurable)
      (fun i => by rw [hvol (B i) (hB i)]; exact hfin i)
      (fun i j hij => (hdisj hij).preimage e)

/-- Every finite non-atomic intensity on positive-dimensional Euclidean space
admits a Poisson point process. -/
theorem exists_poisson_finite {d : ℕ} (k : Fin d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (hna : ∀ x, μ {x} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Set (Space d)), IsPoissonPointProcess P X μ := by
  let e : Plane ≃ᵐ Space d := PolishSpace.measurableEquivOfNotCountable
    (space_not_countable (0 : Fin 2)) (space_not_countable k)
  let ν : Measure Plane := μ.map e.symm
  haveI : IsFiniteMeasure ν := by infer_instance
  have hν : ∀ x, ν {x} = 0 := by
    intro x
    rw [show ν = μ.map e.symm from rfl, Measure.map_apply e.symm.measurable (measurableSet_singleton x)]
    have heq : e.symm ⁻¹' {x} = {e x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hy
        simpa using congrArg e hy
      · intro hy
        subst y
        simp
    rw [heq]
    exact hna (e x)
  obtain ⟨Ω, hΩ, P, hP, X, hX⟩ := poissonExistence ν inferInstance hν
  letI : MeasurableSpace Ω := hΩ
  letI : IsProbabilityMeasure P := hP
  have hmap : ν.map e = μ := by
    rw [show ν = μ.map e.symm from rfl, Measure.map_map e.measurable e.symm.measurable]
    simp
  refine ⟨Ω, inferInstance, P, inferInstance, fun ω => e '' X ω, ?_⟩
  rw [← hmap]
  exact poisson_plane_map_measurableEquiv hX e

end ParetoPeeling.HigherDim
