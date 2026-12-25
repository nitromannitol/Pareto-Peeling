import ParetoPeeling.Steps.Sec3.PoissonPlanarStripCounts
import ParetoPeeling.Steps.Sec3.HammersleyCoupledPoissonCloud

/-! # Source and sink strips for the Hammersley coupling

Disjoint strips of a unit planar Poisson cloud supply the two source rates
and the shared and removed sink rates in the stationary coupling.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- The base-source strip for spatial cutoff `L`. -/
def hammersleyBaseSourceStrip (γ L : ℝ) : Set Plane :=
  planarCoordinateSet (Ioc (-γ) 0) (Ioc 0 L)

/-- The additional-source strip for spatial cutoff `L`. -/
def hammersleyExtraSourceStrip (γ δ L : ℝ) : Set Plane :=
  planarCoordinateSet (Ioc (-δ) (-γ)) (Ioc 0 L)

/-- The shared-sink strip for time cutoff `T`. -/
def hammersleySharedSinkStrip (δ T : ℝ) : Set Plane :=
  planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / δ)) 0)

/-- The removed-sink strip for time cutoff `T`. -/
def hammersleyRemovedSinkStrip (γ δ T : ℝ) : Set Plane :=
  planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) (-(1 / δ)))

/-- The base-source strip has Poisson count of mean `γL`. -/
theorem IsPoissonPointProcess.hasLaw_baseSourceStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ) (hγ : 0 ≤ γ) (hL : 0 ≤ L) :
    HasLaw (fun ω => (Z ω ∩ hammersleyBaseSourceStrip γ L).encard.toNat)
      (poissonMeasure ⟨γ * L, mul_nonneg hγ hL⟩) P := by
  have h := hZ.hasLaw_natCount_coordinate_Ioc (-γ) 0 0 L (by linarith) hL
  convert h using 1 <;> simp [hammersleyBaseSourceStrip]

/-- The additional-source strip has Poisson count of mean `(δ−γ)L`. -/
theorem IsPoissonPointProcess.hasLaw_extraSourceStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ L : ℝ) (hγδ : γ ≤ δ) (hL : 0 ≤ L) :
    HasLaw (fun ω => (Z ω ∩ hammersleyExtraSourceStrip γ δ L).encard.toNat)
      (poissonMeasure ⟨(δ - γ) * L, mul_nonneg (sub_nonneg.mpr hγδ) hL⟩) P := by
  have h := hZ.hasLaw_natCount_coordinate_Ioc (-δ) (-γ) 0 L (by linarith) hL
  convert h using 1 <;> simp [hammersleyExtraSourceStrip]
  congr 1
  apply NNReal.eq
  ring

/-- The shared-sink strip has Poisson count of mean `T/δ`. -/
theorem IsPoissonPointProcess.hasLaw_sharedSinkStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (δ T : ℝ) (hδ : 0 < δ) (hT : 0 ≤ T) :
    HasLaw (fun ω => (Z ω ∩ hammersleySharedSinkStrip δ T).encard.toNat)
      (poissonMeasure ⟨T / δ, div_nonneg hT hδ.le⟩) P := by
  have h := hZ.hasLaw_natCount_coordinate_Ioc 0 T (-(1 / δ)) 0 hT (by
    have hp : 0 ≤ 1 / δ := one_div_nonneg.mpr hδ.le
    linarith)
  convert h using 1 <;> simp [hammersleySharedSinkStrip, div_eq_mul_inv, mul_comm]

/-- The removed-sink strip has Poisson count of mean
`T(1/γ−1/δ)`. -/
theorem IsPoissonPointProcess.hasLaw_removedSinkStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ T : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hT : 0 ≤ T) :
    HasLaw (fun ω => (Z ω ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat)
      (poissonMeasure ⟨T * (1 / γ - 1 / δ),
        mul_nonneg hT (sub_nonneg.mpr (one_div_le_one_div_of_le hγ hγδ))⟩) P := by
  have hrecip : 1 / δ ≤ 1 / γ := one_div_le_one_div_of_le hγ hγδ
  have h := hZ.hasLaw_natCount_coordinate_Ioc 0 T (-(1 / γ)) (-(1 / δ)) hT (by linarith)
  convert h using 1 <;> simp [hammersleyRemovedSinkStrip]
  congr 1
  apply NNReal.eq
  ring

/-- The two source strips and two sink strips in coupling order. -/
def hammersleyCouplingStrips (γ δ T L : ℝ) : Fin 4 → Set Plane :=
  ![hammersleyBaseSourceStrip γ L, hammersleyExtraSourceStrip γ δ L,
    hammersleySharedSinkStrip δ T, hammersleyRemovedSinkStrip γ δ T]

/-- Counts in the two source strips and two sink strips are independent. -/
theorem IsPoissonPointProcess.iIndepFun_hammersleyCouplingStrips
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ T L : ℝ)
    (hγ : 0 < γ) :
    iIndepFun (fun i : Fin 4 => fun ω =>
      (Z ω ∩ hammersleyCouplingStrips γ δ T L i).encard.toNat) P := by
  let B := hammersleyCouplingStrips γ δ T L
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    fin_cases i <;> simp [B, hammersleyCouplingStrips, hammersleyBaseSourceStrip,
      hammersleyExtraSourceStrip, hammersleySharedSinkStrip, hammersleyRemovedSinkStrip,
      measurableSet_planarCoordinateSet, measurableSet_Ioc]
  have hfin : ∀ i, (volume : Measure Plane) (B i) < ∞ := by
    intro i
    fin_cases i <;> simp [B, hammersleyCouplingStrips, hammersleyBaseSourceStrip,
      hammersleyExtraSourceStrip, hammersleySharedSinkStrip, hammersleyRemovedSinkStrip,
      volume_planarCoordinateSet_Ioc] <;> finiteness
  have h01 : Disjoint (hammersleyBaseSourceStrip γ L) (hammersleyExtraSourceStrip γ δ L) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    simp only [hammersleyBaseSourceStrip, hammersleyExtraSourceStrip, planarCoordinateSet,
      Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
    rcases hz1 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    rcases hz2 with ⟨⟨he, hf⟩, ⟨hg, hh⟩⟩
    linarith
  have h02 : Disjoint (hammersleyBaseSourceStrip γ L) (hammersleySharedSinkStrip δ T) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    simp only [hammersleyBaseSourceStrip, hammersleySharedSinkStrip, planarCoordinateSet,
      Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
    rcases hz1 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    rcases hz2 with ⟨⟨he, hf⟩, ⟨hg, hh⟩⟩
    linarith
  have h03 : Disjoint (hammersleyBaseSourceStrip γ L) (hammersleyRemovedSinkStrip γ δ T) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    simp only [hammersleyBaseSourceStrip, hammersleyRemovedSinkStrip, planarCoordinateSet,
      Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
    rcases hz1 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    rcases hz2 with ⟨⟨he, hf⟩, ⟨hg, hh⟩⟩
    linarith
  have h12 : Disjoint (hammersleyExtraSourceStrip γ δ L) (hammersleySharedSinkStrip δ T) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    simp only [hammersleyExtraSourceStrip, hammersleySharedSinkStrip, planarCoordinateSet,
      Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
    rcases hz1 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    rcases hz2 with ⟨⟨he, hf⟩, ⟨hg, hh⟩⟩
    linarith
  have h13 : Disjoint (hammersleyExtraSourceStrip γ δ L) (hammersleyRemovedSinkStrip γ δ T) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    simp only [hammersleyExtraSourceStrip, hammersleyRemovedSinkStrip, planarCoordinateSet,
      Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
    rcases hz1 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    rcases hz2 with ⟨⟨he, hf⟩, ⟨hg, hh⟩⟩
    linarith
  have h23 : Disjoint (hammersleySharedSinkStrip δ T) (hammersleyRemovedSinkStrip γ δ T) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    simp only [hammersleySharedSinkStrip, hammersleyRemovedSinkStrip, planarCoordinateSet,
      Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
    rcases hz1 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    rcases hz2 with ⟨⟨he, hf⟩, ⟨hg, hh⟩⟩
    linarith
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact h01 | exact h01.symm | exact h02 | exact h02.symm |
        exact h03 | exact h03.symm | exact h12 | exact h12.symm | exact h13 | exact h13.symm |
        exact h23 | exact h23.symm
  exact hZ.iIndepFun_natCount 4 B hB hfin hdisj

/-- All sources in the higher-rate process are taken from one strip. -/
def hammersleyAllSourceStrip (δ L : ℝ) : Set Plane :=
  planarCoordinateSet (Ioc (-δ) 0) (Ioc 0 L)

/-- All sinks in the lower-rate process are taken from one strip. -/
def hammersleyAllSinkStrip (γ T : ℝ) : Set Plane :=
  planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / γ)) 0)

/-- The full source strip has Poisson count of mean `δL`. -/
theorem IsPoissonPointProcess.hasLaw_allSourceStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (δ L : ℝ) (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    HasLaw (fun ω => (Z ω ∩ hammersleyAllSourceStrip δ L).encard.toNat)
      (poissonMeasure ⟨δ * L, mul_nonneg hδ hL⟩) P := by
  simpa [hammersleyAllSourceStrip, hammersleyBaseSourceStrip] using
    hZ.hasLaw_baseSourceStrip δ L hδ hL

/-- The full sink strip has Poisson count of mean `T/γ`. -/
theorem IsPoissonPointProcess.hasLaw_allSinkStrip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ T : ℝ) (hγ : 0 < γ) (hT : 0 ≤ T) :
    HasLaw (fun ω => (Z ω ∩ hammersleyAllSinkStrip γ T).encard.toNat)
      (poissonMeasure ⟨T / γ, div_nonneg hT hγ.le⟩) P := by
  simpa [hammersleyAllSinkStrip, hammersleySharedSinkStrip] using
    hZ.hasLaw_sharedSinkStrip γ T hγ hT

/-- For `γ ≤ δ`, the shared-sink strip lies inside the full sink strip. -/
theorem hammersleySharedSinkStrip_subset_all (γ δ T : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    hammersleySharedSinkStrip δ T ⊆ hammersleyAllSinkStrip γ T := by
  have hrecip : 1 / δ ≤ 1 / γ := one_div_le_one_div_of_le hγ hγδ
  intro z hz
  simp only [hammersleySharedSinkStrip, hammersleyAllSinkStrip, planarCoordinateSet,
    Set.mem_setOf_eq, Set.mem_Ioc] at hz ⊢
  exact ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩

/-- The shared sink count does not exceed the full sink count, almost surely. -/
theorem IsPoissonPointProcess.ae_sharedSinkCount_le_all
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ T : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, (Z ω ∩ hammersleySharedSinkStrip δ T).encard.toNat ≤
      (Z ω ∩ hammersleyAllSinkStrip γ T).encard.toNat := by
  have hB : MeasurableSet (hammersleyAllSinkStrip γ T) :=
    measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have hfin : (volume : Measure Plane) (hammersleyAllSinkStrip γ T) < ∞ := by
    rw [hammersleyAllSinkStrip, volume_planarCoordinateSet_Ioc]
    finiteness
  filter_upwards [hZ.ae_finite_inter hB hfin] with ω hω
  have hsub := Set.inter_subset_inter_right (Z ω) (hammersleySharedSinkStrip_subset_all γ δ T hγ hγδ)
  exact ENat.toNat_le_toNat (Set.encard_le_encard hsub) (Set.encard_ne_top_iff.mpr hω)

/-- The full sink strip is the disjoint union of shared and removed sinks. -/
theorem hammersleyAllSinkStrip_eq_union (γ δ T : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    hammersleyAllSinkStrip γ T =
      hammersleySharedSinkStrip δ T ∪ hammersleyRemovedSinkStrip γ δ T := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  have hrecip : 1 / δ ≤ 1 / γ := one_div_le_one_div_of_le hγ hγδ
  have hpos : 0 ≤ 1 / δ := one_div_nonneg.mpr hδ.le
  ext z
  simp only [hammersleyAllSinkStrip, hammersleySharedSinkStrip, hammersleyRemovedSinkStrip,
    planarCoordinateSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioc]
  constructor
  · rintro ⟨ht, hz⟩
    by_cases h : z 1 ≤ -(1 / δ)
    · exact Or.inr ⟨ht, hz.1, h⟩
    · exact Or.inl ⟨ht, lt_of_not_ge h, hz.2⟩
  · rintro (⟨ht, hlo, hhi⟩ | ⟨ht, hlo, hhi⟩)
    · exact ⟨ht, by constructor <;> linarith⟩
    · exact ⟨ht, hlo, by linarith⟩

/-- Shared and removed sink strips are disjoint. -/
theorem hammersleySharedSinkStrip_disjoint_removed (γ δ T : ℝ) :
    Disjoint (hammersleySharedSinkStrip δ T) (hammersleyRemovedSinkStrip γ δ T) := by
  apply Set.disjoint_left.mpr
  intro z hz1 hz2
  simp only [hammersleySharedSinkStrip, hammersleyRemovedSinkStrip, planarCoordinateSet,
    Set.mem_setOf_eq, Set.mem_Ioc] at hz1 hz2
  linarith [hz1.2.1, hz2.2.2]

/-- On finite configurations, the count of removed sinks is the difference
between the full and shared sink counts. -/
theorem hammersleyRemovedSinkCount_eq_sub (Z : Set Plane) (γ δ T : ℝ)
    (hγ : 0 < γ) (hγδ : γ ≤ δ) (hfinite : (Z ∩ hammersleyAllSinkStrip γ T).Finite) :
    (Z ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat =
      (Z ∩ hammersleyAllSinkStrip γ T).encard.toNat -
        (Z ∩ hammersleySharedSinkStrip δ T).encard.toNat := by
  have hpart := hammersleyAllSinkStrip_eq_union γ δ T hγ hγδ
  have hshared : Z ∩ hammersleySharedSinkStrip δ T ⊆ Z ∩ hammersleyAllSinkStrip γ T :=
    Set.inter_subset_inter_right Z (by rw [hpart]; exact Set.subset_union_left)
  have hremoved : Z ∩ hammersleyRemovedSinkStrip γ δ T ⊆ Z ∩ hammersleyAllSinkStrip γ T :=
    Set.inter_subset_inter_right Z (by rw [hpart]; exact Set.subset_union_right)
  have hd : Disjoint (Z ∩ hammersleySharedSinkStrip δ T) (Z ∩ hammersleyRemovedSinkStrip γ δ T) :=
    (hammersleySharedSinkStrip_disjoint_removed γ δ T).mono Set.inter_subset_right Set.inter_subset_right
  have hcount : (Z ∩ hammersleyAllSinkStrip γ T).encard.toNat =
      (Z ∩ hammersleySharedSinkStrip δ T).encard.toNat +
        (Z ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat := by
    rw [hpart, Set.inter_union_distrib_left, Set.encard_union_eq hd,
      ENat.toNat_add (Set.encard_ne_top_iff.mpr (hfinite.subset hshared))
        (Set.encard_ne_top_iff.mpr (hfinite.subset hremoved))]
  omega

end ParetoPeeling
