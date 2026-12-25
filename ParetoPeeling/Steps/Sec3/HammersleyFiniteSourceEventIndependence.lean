import ParetoPeeling.Steps.Sec3.HammersleyFiniteSourceLaw
import ParetoPeeling.Steps.Sec3.HammersleySourceEventIndependence
import ParetoPeeling.Steps.Sec3.PoissonFiniteConfiguration

/-! # Independence of bounded source counts and future events

Counts of a finite source configuration are jointly independent of counts
in disjoint future event regions.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- Counts of a bounded source configuration in disjoint measurable sets and
counts in disjoint positive-time event regions are jointly independent. -/
theorem IsPoissonPointProcess.iIndepFun_finiteSource_future_counts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ)
    (F : Ω → FinitePointConfiguration ℝ)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L)
    (k m : ℕ) (B : Fin k → Set ℝ) (C : Fin m → Set Plane)
    (hB : ∀ i, MeasurableSet (B i)) (hBdisj : Pairwise (Function.onFun Disjoint B))
    (hC : ∀ j, MeasurableSet (C j)) (hCfin : ∀ j, (volume : Measure Plane) (C j) < ∞)
    (hCpos : ∀ j z, z ∈ C j → 0 < z 0) (hCdisj : Pairwise (Function.onFun Disjoint C)) :
    iIndepFun (fun (i : Fin (k + m)) (ω : Ω) => Fin.addCases (motive := fun _ => ℕ)
      (fun a => (F ω).count (B a)) (fun b => (Z ω ∩ C b).encard.toNat) i) P := by
  classical
  let D : Fin k → Set ℝ := fun i => B i ∩ Ioc 0 L
  have hD (i : Fin k) : MeasurableSet (D i) := (hB i).inter measurableSet_Ioc
  have hDpos (i : Fin k) : D i ⊆ Ioi 0 := fun _ hx => hx.2.1
  have hDfin (i : Fin k) : (volume : Measure ℝ) (D i) < ∞ :=
    (measure_mono Set.inter_subset_right).trans_lt (by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top)
  have hDdisj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact (hBdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hind := hZ.iIndepFun_source_future_counts γ k m D C hD hDpos hDfin hDdisj
    hC hCfin hCpos hCdisj
  apply hind.congr
  intro i
  induction i using Fin.addCases with
  | left i =>
    filter_upwards [hFpts] with ω hω
    have hset : (hammersleyPoissonSources (Z ω) γ ∩ Iic L) ∩ B i =
        hammersleyPoissonSources (Z ω) γ ∩ D i := by
      ext x
      simp only [D, mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨hx, hxL⟩, hxB⟩
        exact ⟨hx, hxB, hammersleyPoissonSources_subset_Ioi (Z ω) γ hx, hxL⟩
      · rintro ⟨hx, hxB, hx0, hxL⟩
        exact ⟨⟨hx, hxL⟩, hxB⟩
    simp only [Fin.addCases_left]
    rw [FinitePointConfiguration.count_eq_encard_inter, hω, hset]
  | right j =>
    filter_upwards [] with ω
    simp only [Fin.addCases_right]

/-- Counts of bounded source and future configurations in disjoint measurable
sets are jointly independent. -/
theorem IsPoissonPointProcess.iIndepFun_finiteSource_finiteFuture_counts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ)
    (F : Ω → FinitePointConfiguration ℝ)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : (volume : Measure Plane) R < ∞)
    (hRpos : ∀ z ∈ R, 0 < z 0) (G : Ω → FinitePointConfiguration Plane)
    (hGpts : ∀ᵐ ω ∂P, ((G ω).points : Set Plane) = Z ω ∩ R)
    (k m : ℕ) (B : Fin k → Set ℝ) (C : Fin m → Set Plane)
    (hB : ∀ i, MeasurableSet (B i)) (hBdisj : Pairwise (Function.onFun Disjoint B))
    (hC : ∀ j, MeasurableSet (C j)) (hCdisj : Pairwise (Function.onFun Disjoint C)) :
    iIndepFun (fun (i : Fin (k + m)) (ω : Ω) => Fin.addCases (motive := fun _ => ℕ)
      (fun a => (F ω).count (B a)) (fun b => (G ω).count (C b)) i) P := by
  let D : Fin m → Set Plane := fun j => R ∩ C j
  have hD (j : Fin m) : MeasurableSet (D j) := hR.inter (hC j)
  have hDfin (j : Fin m) : (volume : Measure Plane) (D j) < ∞ :=
    (measure_mono Set.inter_subset_left).trans_lt hRfin
  have hDpos (j : Fin m) z (hz : z ∈ D j) : 0 < z 0 := hRpos z hz.1
  have hDdisj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact (hCdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hind := hZ.iIndepFun_finiteSource_future_counts γ L F hFpts k m B D
    hB hBdisj hD hDfin hDpos hDdisj
  apply hind.congr
  intro i
  induction i using Fin.addCases with
  | left i =>
    filter_upwards [] with ω
    simp only [Fin.addCases_left]
  | right j =>
    filter_upwards [hGpts] with ω hω
    simp only [Fin.addCases_right]
    rw [FinitePointConfiguration.count_eq_encard_inter, hω, Set.inter_assoc]


end ParetoPeeling
