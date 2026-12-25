import ParetoPeeling.Steps.Sec3.HammersleyPoissonSources

/-! # Point-process laws of Hammersley sources

Counts of projected source particles in disjoint measurable sets are
independent Poisson variables with the expected one-dimensional intensity.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- A positive source set is the projection of the corresponding planar
source strip. -/
theorem hammersleyPoissonSources_inter (Z : Set Plane) (γ : ℝ) {B : Set ℝ}
    (hB : B ⊆ Ioi 0) :
    hammersleyPoissonSources Z γ ∩ B =
      (fun z : Plane => z 1) '' (Z ∩ planarCoordinateSet (Ioc (-γ) 0) B) := by
  ext x
  simp only [hammersleyPoissonSources, planarCoordinateSet, Set.mem_inter_iff,
    Set.mem_image, Set.mem_setOf_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨z, ⟨hz, hzlo, hzhi, hpos⟩, rfl⟩, hx⟩
    exact ⟨z, ⟨hz, ⟨hzlo, hzhi⟩, hx⟩, rfl⟩
  · rintro ⟨z, ⟨hz, ⟨hzlo, hzhi⟩, hzB⟩, rfl⟩
    exact ⟨⟨z, ⟨hz, hzlo, hzhi, hB hzB⟩, rfl⟩, hzB⟩

/-- Spatial projection preserves source-strip counts when spatial
coordinates in the cloud are distinct. -/
theorem hammersleyPoissonSources_inter_encard (Z : Set Plane) (γ : ℝ) {B : Set ℝ}
    (hB : B ⊆ Ioi 0) (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y) :
    (hammersleyPoissonSources Z γ ∩ B).encard =
      (Z ∩ planarCoordinateSet (Ioc (-γ) 0) B).encard := by
  rw [hammersleyPoissonSources_inter Z γ hB]
  apply Set.InjOn.encard_image
  intro x hx y hy hxy
  exact hcoord x hx.1 y hy.1 hxy

/-- A positive source set of finite volume has a Poisson count with mean
`γ` times its volume. -/
theorem IsPoissonPointProcess.hasLaw_hammersleySourceCount
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ : ℝ) (hγ : 0 ≤ γ)
    {B : Set ℝ} (hB : MeasurableSet B) (hpos : B ⊆ Ioi 0)
    (hfin : (volume : Measure ℝ) B < ∞) :
    HasLaw (fun ω => (hammersleyPoissonSources (Z ω) γ ∩ B).encard.toNat)
      (poissonMeasure (⟨γ, hγ⟩ * ((volume : Measure ℝ) B).toNNReal)) P := by
  let S := planarCoordinateSet (Ioc (-γ) 0) B
  have hS : MeasurableSet S := measurableSet_planarCoordinateSet measurableSet_Ioc hB
  have hvol : (volume : Measure Plane) S = ENNReal.ofReal γ * (volume : Measure ℝ) B := by
    rw [volume_planarCoordinateSet measurableSet_Ioc hB, Real.volume_Ioc]
    simp
  have hSfin : (volume : Measure Plane) S < ∞ := by
    rw [hvol]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hparam : ((volume : Measure Plane) S).toNNReal =
      ⟨γ, hγ⟩ * ((volume : Measure ℝ) B).toNNReal := by
    rw [hvol, ENNReal.toNNReal_mul]
    congr 1
    apply NNReal.eq
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hγ]
    rfl
  have hcount := hZ.hasLaw_natCount hS hSfin
  rw [hparam] at hcount
  apply hcount.congr
  have hties := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun C hC hCK => ?_⟩
    simp)
  filter_upwards [hties] with ω hcoord
  have h := hammersleyPoissonSources_inter_encard (Z ω) γ hpos
    (fun x hx y hy he => hcoord x hx y hy (Or.inr he))
  exact congrArg ENat.toNat h

/-- Counts of source particles in pairwise disjoint positive finite-volume
sets are independent. -/
theorem IsPoissonPointProcess.iIndepFun_hammersleySourceCounts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ : ℝ) (k : ℕ) (B : Fin k → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i)) (hpos : ∀ i, B i ⊆ Ioi 0)
    (hfin : ∀ i, (volume : Measure ℝ) (B i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => (hammersleyPoissonSources (Z ω) γ ∩ B i).encard.toNat) P := by
  let S : Fin k → Set Plane := fun i => planarCoordinateSet (Ioc (-γ) 0) (B i)
  have hS (i : Fin k) : MeasurableSet (S i) := measurableSet_planarCoordinateSet measurableSet_Ioc (hB i)
  have hSfin (i : Fin k) : (volume : Measure Plane) (S i) < ∞ := by
    rw [show S i = planarCoordinateSet (Ioc (-γ) 0) (B i) from rfl,
      volume_planarCoordinateSet measurableSet_Ioc (hB i), Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin i)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hi' : z 1 ∈ B i := hi.2
    have hj' : z 1 ∈ B j := hj.2
    exact Set.disjoint_left.mp (hdisj hij) hi' hj'
  have hind := hZ.iIndepFun_natCount k S hS hSfin hSdisj
  apply hind.congr
  intro i
  have hties := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun C hC hCK => ?_⟩
    simp)
  filter_upwards [hties] with ω hcoord
  have h := hammersleyPoissonSources_inter_encard (Z ω) γ (hpos i)
    (fun x hx y hy he => hcoord x hx y hy (Or.inr he))
  exact (congrArg ENat.toNat h).symm

/-- Source counts in any finite family of pairwise disjoint positive
finite-volume sets are independent. -/
theorem IsPoissonPointProcess.iIndepFun_hammersleySourceCounts_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ : ℝ) (B : ι → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i)) (hpos : ∀ i, B i ⊆ Ioi 0)
    (hfin : ∀ i, (volume : Measure ℝ) (B i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => (hammersleyPoissonSources (Z ω) γ ∩ B i).encard.toNat) P := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hd : Pairwise (Function.onFun Disjoint (B ∘ e)) := by
    intro i j hij
    exact hdisj (fun he => hij (e.injective he))
  have h := hZ.iIndepFun_hammersleySourceCounts γ (Fintype.card ι) (B ∘ e)
    (fun i => hB (e i)) (fun i => hpos (e i)) (fun i => hfin (e i)) hd
  apply iIndepFun.of_precomp e.surjective
  simpa only [Function.comp_def] using h

end ParetoPeeling
