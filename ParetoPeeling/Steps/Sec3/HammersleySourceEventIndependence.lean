import ParetoPeeling.Steps.Sec3.HammersleySourcePointProcess

/-! # Independence of sources and future event counts

Finite disjoint source-set counts and future event-region counts are jointly
independent because their planar preimages occupy disjoint time half-planes.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- Counts in disjoint positive source sets and disjoint future planar event
sets are jointly independent. -/
theorem IsPoissonPointProcess.iIndepFun_source_future_counts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ : ℝ) (k m : ℕ)
    (B : Fin k → Set ℝ) (C : Fin m → Set Plane)
    (hB : ∀ i, MeasurableSet (B i)) (hpos : ∀ i, B i ⊆ Ioi 0)
    (hBfin : ∀ i, (volume : Measure ℝ) (B i) < ∞)
    (hBdisj : Pairwise (Function.onFun Disjoint B))
    (hC : ∀ j, MeasurableSet (C j)) (hCfin : ∀ j, (volume : Measure Plane) (C j) < ∞)
    (hCpos : ∀ j z, z ∈ C j → 0 < z 0) (hCdisj : Pairwise (Function.onFun Disjoint C)) :
    iIndepFun (fun (i : Fin (k + m)) (ω : Ω) => Fin.addCases (motive := fun _ => ℕ)
      (fun a => (hammersleyPoissonSources (Z ω) γ ∩ B a).encard.toNat)
      (fun b => (Z ω ∩ C b).encard.toNat) i) P := by
  let S : Fin k → Set Plane := fun i => planarCoordinateSet (Ioc (-γ) 0) (B i)
  let D : Fin (k + m) → Set Plane := Fin.addCases S C
  have hS (i : Fin k) : MeasurableSet (S i) := measurableSet_planarCoordinateSet measurableSet_Ioc (hB i)
  have hSfin (i : Fin k) : (volume : Measure Plane) (S i) < ∞ := by
    rw [show S i = planarCoordinateSet (Ioc (-γ) 0) (B i) from rfl,
      volume_planarCoordinateSet measurableSet_Ioc (hB i), Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hBfin i)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact Set.disjoint_left.mp (hBdisj hij) hi.2 hj.2
  have hSC (i : Fin k) (j : Fin m) : Disjoint (S i) (C j) := by
    apply Set.disjoint_left.mpr
    intro z hz hc
    have hn : z 0 ≤ 0 := hz.1.2
    exact (not_lt_of_ge hn) (hCpos j z hc)
  have hD : ∀ i, MeasurableSet (D i) := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [D, Fin.addCases_left] using hS i
    | right j => simpa only [D, Fin.addCases_right] using hC j
  have hDfin : ∀ i, (volume : Measure Plane) (D i) < ∞ := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [D, Fin.addCases_left] using hSfin i
    | right j => simpa only [D, Fin.addCases_right] using hCfin j
  have hDdisj : Pairwise (Function.onFun Disjoint D) := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      intro j hij
      induction j using Fin.addCases with
      | left j =>
        have hij' : i ≠ j := fun h => hij (by subst j; rfl)
        simpa only [Function.onFun, D, Fin.addCases_left] using hSdisj hij'
      | right j => simpa only [Function.onFun, D, Fin.addCases_left, Fin.addCases_right] using hSC i j
    | right i =>
      intro j hij
      induction j using Fin.addCases with
      | left j => simpa only [Function.onFun, D, Fin.addCases_left, Fin.addCases_right] using (hSC j i).symm
      | right j =>
        have hij' : i ≠ j := fun h => hij (by subst j; rfl)
        simpa only [Function.onFun, D, Fin.addCases_right] using hCdisj hij'
  have hind := hZ.iIndepFun_natCount (k + m) D hD hDfin hDdisj
  apply hind.congr
  intro i
  induction i using Fin.addCases with
  | left i =>
    have hties := prop31NoTiesStep_holds Ω P Z volume hZ (by
      intro K hK
      refine ⟨1, fun E hE hEK => ?_⟩
      simp)
    filter_upwards [hties] with ω hcoord
    have h := hammersleyPoissonSources_inter_encard (Z ω) γ (hpos i)
      (fun x hx y hy he => hcoord x hx y hy (Or.inr he))
    simpa only [D, S, Fin.addCases_left] using (congrArg ENat.toNat h).symm
  | right j =>
    filter_upwards [] with ω
    simp only [D, Fin.addCases_right]

end ParetoPeeling
