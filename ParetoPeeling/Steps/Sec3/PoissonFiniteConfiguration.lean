import ParetoPeeling.Steps.Sec3.FiniteConfigurationMeasurableLift
import ParetoPeeling.Steps.Sec3.PoissonPlanarStripCounts
import ParetoPeeling.Steps.Sec3.HammersleyFiniteSourceLaw

/-! # Bounded Poisson point configurations

A restriction of a Poisson point process to a finite-intensity measurable
region has a measurable finite-configuration representative.
-/

open Set MeasureTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- A finite-intensity restriction of a Poisson process admits a measurable
finite-configuration representative. -/
theorem IsPoissonPointProcess.exists_measurable_restrictionConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    {μ : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : μ R < ∞) :
    ∃ F : Ω → FinitePointConfiguration Plane, Measurable F ∧
      ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = Z ω ∩ R := by
  let X : Ω → Set Plane := fun ω => Z ω ∩ R
  let N : Set Plane → Ω → ℕ∞ := fun B ω => (Z ω ∩ (R ∩ B)).encard
  have hN (B : Set Plane) (hB : MeasurableSet B) : Measurable (N B) :=
    hZ.measurable_encard_inter (R ∩ B) (hR.inter hB)
      ((measure_mono Set.inter_subset_left).trans_lt hRfin)
  have hgood : ∀ᵐ ω ∂P, (X ω).Finite ∧ ∀ B, MeasurableSet B → (X ω ∩ B).encard = N B ω := by
    filter_upwards [hZ.ae_finite_inter hR hRfin] with ω hfinite
    refine ⟨hfinite, ?_⟩
    intro B hB
    simp only [X, N, Set.inter_assoc]
  exact exists_measurable_finiteConfiguration_of_count_representation P X N hN hgood

/-- Counts of a finite Poisson restriction on disjoint measurable sets are
jointly independent. -/
theorem IsPoissonPointProcess.iIndepFun_restrictionConfiguration_counts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    {μ : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : μ R < ∞)
    (F : Ω → FinitePointConfiguration Plane)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = Z ω ∩ R)
    (k : ℕ) (B : Fin k → Set Plane) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    ProbabilityTheory.iIndepFun (fun i ω => (F ω).count (B i)) P := by
  let C : Fin k → Set Plane := fun i => R ∩ B i
  have hC (i) : MeasurableSet (C i) := hR.inter (hB i)
  have hCfin (i) : μ (C i) < ∞ := (measure_mono Set.inter_subset_left).trans_lt hRfin
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    exact (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hind := hZ.iIndepFun_natCount k C hC hCfin hCdisj
  apply hind.congr
  intro i
  filter_upwards [hFpts] with ω hω
  rw [FinitePointConfiguration.count_eq_encard_inter, hω, Set.inter_assoc]

/-- A measurable count of a finite Poisson restriction has the Poisson law
with the intensity of the corresponding intersection. -/
theorem IsPoissonPointProcess.hasLaw_restrictionConfiguration_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    {μ : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : μ R < ∞)
    (F : Ω → FinitePointConfiguration Plane)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = Z ω ∩ R)
    (B : Set Plane) (hB : MeasurableSet B) :
    ProbabilityTheory.HasLaw (fun ω => (F ω).count B)
      (ProbabilityTheory.poissonMeasure (μ (R ∩ B)).toNNReal) P := by
  apply (hZ.hasLaw_natCount (hR.inter hB)
    ((measure_mono Set.inter_subset_left).trans_lt hRfin)).congr
  filter_upwards [hFpts] with ω hω
  rw [FinitePointConfiguration.count_eq_encard_inter, hω, Set.inter_assoc]


/-- Disjoint counts of a finite Poisson restriction are independent for any
finite index type. -/
theorem IsPoissonPointProcess.iIndepFun_restrictionConfiguration_counts_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : Ω → Set Plane}
    {μ : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : μ R < ∞)
    (F : Ω → FinitePointConfiguration Plane)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = Z ω ∩ R)
    (B : ι → Set Plane) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    ProbabilityTheory.iIndepFun (fun i ω => (F ω).count (B i)) P := by
  classical
  let e := Fintype.equivFin ι
  let C : Fin (Fintype.card ι) → Set Plane := fun i => B (e.symm i)
  have hC (i) : MeasurableSet (C i) := hB _
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    exact hdisj (fun heq => hij (e.symm.injective heq))
  have hind := hZ.iIndepFun_restrictionConfiguration_counts R hR hRfin F hFpts _ C hC hCdisj
  have hind' := hind.precomp e.injective
  simpa [Function.comp_def, C] using hind'


end ParetoPeeling
