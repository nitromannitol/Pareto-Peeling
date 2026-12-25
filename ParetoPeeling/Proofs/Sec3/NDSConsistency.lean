import ParetoPeeling.Steps.Sec3.Prop32
import ParetoPeeling.Steps.Sec3.Lemma31

/-! # Proposition 3.2 and Lemma 3.1 (corrected)

* `prop32`: Proposition 3.2 (`Prop32NDSConsistencyStmt`) from the literature input of Proposition 3.1
  (`LongestChainBoxInput`, [Cal16, Theorem 3]) alone, through `prop32_of_steps` and the fixed-set upper bound
  `prop31FixedSetUpperStep_of_input`.
* `lemma31Corrected`: Lemma 3.1, corrected (`Lemma31NDSChangeOfVariablesCorrectedStmt`), unconditional:
  `lemma31Corrected_of_steps` with the two steps proved here.

**The law step.** For a Poisson point process `Y` of mean measure `ν` and a Borel `S` inside a box, the event
`{p(ℓ(Y ∩ S))}` is, up to a null set, the event that `p` holds for the largest count of a chain of cells of all fine
enough dyadic grids (`IsPoissonPointProcess.nullMeasurableSet_longestChain`), and its probability is the limit of
probabilities computed from independent Poisson counts with means `ν(S ∩ cell)` only
(`IsPoissonPointProcess.tendsto_cellChainMax`, from `ParetoPeeling.Proofs.Sec3.LongestChain`). A general Borel `S`
is exhausted by the boxes `[-(K+1), K+1]²`: `ℓ(Y ∩ S) = sup_K ℓ(Y ∩ S ∩ [-(K+1), K+1]²)`, so the events
`{j < ℓ(Y ∩ S)}` are increasing unions of events of the bounded case. A law on `ℕ∞` is determined by the
probabilities of `{j < ·}`, `j ∈ ℕ` (`measure_ext_of_Ioi`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ParetoPeeling

universe u u'

/-! ## Laws and a.e.-measurability on `ℕ∞` -/

/-- A map to `ℕ∞` whose events `{j < F}`, `j ∈ ℕ`, are null-measurable is a.e.-measurable. -/
lemma aemeasurable_of_nullMeasurableSet_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℕ∞}
    (h : ∀ j : ℕ, NullMeasurableSet {ω | (j : ℕ∞) < F ω} P) : AEMeasurable F P := by
  have hsing : ∀ x : ℕ∞, NullMeasurableSet (F ⁻¹' {x}) P := by
    intro x
    induction x using ENat.recTopCoe with
    | top =>
      have hT : F ⁻¹' {⊤} = ⋂ j : ℕ, {ω | (j : ℕ∞) < F ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
        constructor
        · intro hω j
          rw [hω]
          exact ENat.coe_lt_top j
        · intro hω
          by_contra hne
          have := hω (F ω).toNat
          rw [ENat.coe_toNat hne] at this
          exact lt_irrefl _ this
      rw [hT]
      exact NullMeasurableSet.iInter fun j => h j
    | coe n =>
      cases n with
      | zero =>
        have h0 : F ⁻¹' {((0 : ℕ) : ℕ∞)} = {ω | ((0 : ℕ) : ℕ∞) < F ω}ᶜ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt,
            Nat.cast_zero, nonpos_iff_eq_zero]
        rw [h0]
        exact (h 0).compl
      | succ j =>
        have hs : F ⁻¹' {((j + 1 : ℕ) : ℕ∞)} =
            {ω | (j : ℕ∞) < F ω} \ {ω | ((j + 1 : ℕ) : ℕ∞) < F ω} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_setOf_eq, not_lt]
          constructor
          · intro hω
            rw [hω]
            exact ⟨by exact_mod_cast Nat.lt_succ_self j, le_rfl⟩
          · rintro ⟨h1, h2⟩
            refine le_antisymm h2 ?_
            have := (ENat.add_one_le_iff (ENat.coe_ne_top j)).2 h1
            exact_mod_cast this
        rw [hs]
        exact (h j).diff (h (j + 1))
  refine NullMeasurable.aemeasurable fun U _ => ?_
  rw [← Set.biUnion_preimage_singleton]
  exact NullMeasurableSet.biUnion U.to_countable fun x _ => hsing x

/-- Two probability measures on `ℕ∞` which agree on the sets `{x | j < x}`, `j ∈ ℕ`, are equal. -/
lemma measure_ext_of_Ioi {μ μ' : Measure ℕ∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h : ∀ j : ℕ, μ (Set.Ioi (j : ℕ∞)) = μ' (Set.Ioi (j : ℕ∞))) : μ = μ' := by
  have hanti : Antitone fun j : ℕ => Set.Ioi (j : ℕ∞) := fun i j hij =>
    Set.Ioi_subset_Ioi (by exact_mod_cast hij)
  refine Measure.ext_of_singleton fun x => ?_
  induction x using ENat.recTopCoe with
  | top =>
    have hT : ({⊤} : Set ℕ∞) = ⋂ j : ℕ, Set.Ioi (j : ℕ∞) := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Ioi]
      constructor
      · rintro rfl j
        exact ENat.coe_lt_top j
      · intro hx
        by_contra hne
        have := hx x.toNat
        rw [ENat.coe_toNat hne] at this
        exact lt_irrefl _ this
    rw [hT, hanti.measure_iInter (fun _ => MeasurableSet.of_discrete.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
      hanti.measure_iInter (fun _ => MeasurableSet.of_discrete.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact iInf_congr h
  | coe n =>
    cases n with
    | zero =>
      have h0 : ({((0 : ℕ) : ℕ∞)} : Set ℕ∞) = (Set.Ioi ((0 : ℕ) : ℕ∞))ᶜ := by
        ext x
        simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_Ioi, not_lt, Nat.cast_zero,
          nonpos_iff_eq_zero]
      rw [h0, prob_compl_eq_one_sub MeasurableSet.of_discrete, prob_compl_eq_one_sub MeasurableSet.of_discrete,
        h 0]
    | succ j =>
      have hs : ({((j + 1 : ℕ) : ℕ∞)} : Set ℕ∞) = Set.Ioi (j : ℕ∞) \ Set.Ioi ((j + 1 : ℕ) : ℕ∞) := by
        ext x
        simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ioi, not_lt]
        constructor
        · rintro rfl
          exact ⟨by exact_mod_cast Nat.lt_succ_self j, le_rfl⟩
        · rintro ⟨h1, h2⟩
          refine le_antisymm h2 ?_
          have := (ENat.add_one_le_iff (ENat.coe_ne_top j)).2 h1
          exact_mod_cast this
      have hsub : Set.Ioi ((j + 1 : ℕ) : ℕ∞) ⊆ Set.Ioi (j : ℕ∞) := hanti (Nat.le_succ j)
      rw [hs, measure_sdiff hsub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top _ _),
        measure_sdiff hsub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top _ _), h j, h (j + 1)]

/-! ## The longest chain of a Poisson process in a bounded set: null-measurability -/

/-- For a Poisson process `Y`, a Borel `S ⊆ [a, b]` of finite mean measure and any property `p` of the length, the
event `{p(ℓ(Y ∩ S))}` is null-measurable: up to a null set it is the event that `p` holds for the largest count of a
chain of cells (`cellChainMax`) of all fine enough grids. -/
lemma IsPoissonPointProcess.nullMeasurableSet_longestChain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Set Plane} {μ : Measure Plane} (h : IsPoissonPointProcess P Y μ) {a b : Plane} (h0 : a 0 < b 0)
    (h1 : a 1 < b 1) {S : Set Plane} (hS : MeasurableSet S) (hSR : S ⊆ rect a b) (hμS : μ S < ⊤)
    (p : ℕ∞ → Prop) : NullMeasurableSet {ω | p (longestChain (Y ω ∩ S))} P := by
  have hB : ∀ m c, MeasurableSet (S ∩ gridCellSet a b m c) := fun m c =>
    hS.inter (measurableSet_gridCellSet a b m c)
  have hμB : ∀ m c, μ (S ∩ gridCellSet a b m c) < ⊤ := fun m c =>
    (measure_mono Set.inter_subset_left).trans_lt hμS
  set A : ℕ → Set Ω := fun m =>
    {ω | p (cellChainMax (cellLE m) (fun c => (Y ω ∩ (S ∩ gridCellSet a b m c)).encard))} with hAdef
  have hNm : ∀ m, Measurable (fun ω (c : Fin (2 ^ m * 2 ^ m)) => (Y ω ∩ (S ∩ gridCellSet a b m c)).encard) :=
    fun m => measurable_pi_lambda _ fun c => h.measurable_encard_inter _ (hB m c) (hμB m c)
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    hNm m (Set.to_countable {n : Fin (2 ^ m * 2 ^ m) → ℕ∞ | p (cellChainMax (cellLE m) n)}).measurableSet
  have hev : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, (ω ∈ A m ↔ p (longestChain (Y ω ∩ S))) := by
    filter_upwards [h.ae_finite_inter hS hμS] with ω hfin
    have hF : ((hfin.toFinset : Finset Plane) : Set Plane) ⊆ rect a b := by
      rw [hfin.coe_toFinset]
      exact Set.inter_subset_right.trans hSR
    filter_upwards [eventually_longestChain_eq_cellChainMax h0 h1 hfin.toFinset hF] with m hm
    rw [hfin.coe_toFinset] at hm
    simp only [hAdef, Set.mem_setOf_eq, hm, Set.inter_assoc]
  set A' := {ω | ∀ᶠ m in atTop, ω ∈ A m} with hA'def
  have hA' : MeasurableSet A' := by
    have : A' = ⋃ N, ⋂ m ≥ N, A m := by
      ext ω
      simp [hA'def, eventually_atTop]
    rw [this]
    exact MeasurableSet.iUnion fun N => MeasurableSet.biInter (Set.to_countable _) fun m _ => hAm m
  have hiff : ∀ᵐ ω ∂P, (ω ∈ A' ↔ p (longestChain (Y ω ∩ S))) := by
    filter_upwards [hev] with ω hω
    constructor
    · intro hin
      obtain ⟨m, hm1, hm2⟩ := (hin.and hω).exists
      exact hm2.1 hm1
    · intro hp
      exact hω.mono fun m hm => hm.2 hp
  refine hA'.nullMeasurableSet.congr ?_
  filter_upwards [hiff] with ω hω
  exact propext hω

/-! ## Exhaustion by boxes -/

/-- Auxiliary (not a paper object): the box `[-(K+1), K+1]²`. -/
def bigBox (K : ℕ) : Set Plane :=
  rect (pt (-((K : ℝ) + 1)) (-((K : ℝ) + 1))) (pt ((K : ℝ) + 1) ((K : ℝ) + 1))

lemma bigBox_mono : Monotone bigBox := by
  intro K K' hKK' z hz
  have h : (K : ℝ) ≤ K' := by exact_mod_cast hKK'
  simp only [bigBox, rect, pt_zero, pt_one, Set.mem_setOf_eq] at hz ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hz
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma iUnion_bigBox : ⋃ K, bigBox K = Set.univ := by
  refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ?_
  obtain ⟨K, hK⟩ := exists_nat_ge (|z 0| + |z 1|)
  refine ⟨K, ?_⟩
  simp only [bigBox, rect, pt_zero, pt_one, Set.mem_setOf_eq]
  have h0 := abs_le.1 (show |z 0| ≤ (K : ℝ) + 1 by linarith [abs_nonneg (z 1)])
  have h1 := abs_le.1 (show |z 1| ≤ (K : ℝ) + 1 by linarith [abs_nonneg (z 0)])
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

lemma bigBox_lt (K : ℕ) (i : Fin 2) :
    (pt (-((K : ℝ) + 1)) (-((K : ℝ) + 1))) i < (pt ((K : ℝ) + 1) ((K : ℝ) + 1)) i := by
  have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  fin_cases i <;> simp <;> linarith

/-- `ℓ` of an increasing union is the supremum of the `ℓ`'s (a finite chain lies in one of the sets). -/
lemma longestChain_iUnion_of_monotone {A : ℕ → Set Plane} (hA : Monotone A) :
    longestChain (⋃ K, A K) = ⨆ K, longestChain (A K) := by
  refine le_antisymm ?_ (iSup_le fun K => longestChain_mono (Set.subset_iUnion A K))
  by_cases hM : (⨆ K, longestChain (A K)) = ⊤
  · rw [hM]
    exact le_top
  rw [← ENat.coe_toNat hM]
  refine longestChain_le_of_forall_finset fun F hFA hFc => ?_
  have hex : ∀ z ∈ F, ∃ K, z ∈ A K := fun z hz => Set.mem_iUnion.1 (hFA (Finset.mem_coe.2 hz))
  choose! Kf hKf using hex
  have hFM : (F : Set Plane) ⊆ A (F.sup Kf) := fun z hz =>
    hA (Finset.le_sup (f := Kf) (Finset.mem_coe.1 hz)) (hKf z (Finset.mem_coe.1 hz))
  have hle : ((F.card : ℕ) : ℕ∞) ≤ (((⨆ K, longestChain (A K)).toNat : ℕ) : ℕ∞) := by
    rw [ENat.coe_toNat hM, ← Set.encard_coe_eq_coe_finsetCard]
    exact le_iSup_of_le (F.sup Kf) (le_iSup₂_of_le (F : Set Plane) hFM (le_iSup_of_le hFc le_rfl))
  exact_mod_cast hle

lemma longestChain_inter_eq_iSup (Z S : Set Plane) :
    longestChain (Z ∩ S) = ⨆ K, longestChain (Z ∩ (S ∩ bigBox K)) := by
  have hU : Z ∩ S = ⋃ K, Z ∩ (S ∩ bigBox K) := by
    rw [← Set.inter_iUnion, ← Set.inter_iUnion, iUnion_bigBox, Set.inter_univ]
  rw [hU]
  exact longestChain_iUnion_of_monotone fun K K' h =>
    Set.inter_subset_inter_right _ (Set.inter_subset_inter_right _ (bigBox_mono h))

/-- `{j < ℓ(Z ∩ S)} = ⋃_K {j < ℓ(Z ∩ S ∩ [-(K+1), K+1]²)}`. -/
lemma setOf_lt_longestChain_eq_iUnion {Ω₀ : Type*} (Z : Ω₀ → Set Plane) (S : Set Plane) (j : ℕ) :
    {ω | (j : ℕ∞) < longestChain (Z ω ∩ S)} = ⋃ K, {ω | (j : ℕ∞) < longestChain (Z ω ∩ (S ∩ bigBox K))} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [longestChain_inter_eq_iSup (Z ω) S, lt_iSup_iff]

lemma monotone_setOf_lt_longestChain {Ω₀ : Type*} (Z : Ω₀ → Set Plane) (S : Set Plane) (j : ℕ) :
    Monotone fun K => {ω | (j : ℕ∞) < longestChain (Z ω ∩ (S ∩ bigBox K))} := fun _ _ h _ hω =>
  lt_of_lt_of_le hω (longestChain_mono
    (Set.inter_subset_inter_right _ (Set.inter_subset_inter_right _ (bigBox_mono h))))

/-! ## The law step -/

/-- `Lemma31LawStep` holds: the law of `ℓ(Y ∩ S)` depends only on the mean measure of `Y`. -/
theorem lemma31LawStep_holds : Lemma31LawStep.{u, u'} := by
  intro Ω _ P _ Y Ω' _ P' _ Y' ν hY hY' hν S hS
  have hK : ∀ K, MeasurableSet (S ∩ bigBox K) ∧ ν (S ∩ bigBox K) < ⊤ := fun K =>
    ⟨hS.inter (isClosed_rect _ _).measurableSet, (measure_mono Set.inter_subset_right).trans_lt (hν _ _)⟩
  have hEeq : ∀ j K : ℕ, P {ω | (j : ℕ∞) < longestChain (Y ω ∩ (S ∩ bigBox K))} =
      P' {ω | (j : ℕ∞) < longestChain (Y' ω ∩ (S ∩ bigBox K))} := fun j K =>
    tendsto_nhds_unique
      (hY.tendsto_cellChainMax (bigBox_lt K 0) (bigBox_lt K 1) (hK K).1 Set.inter_subset_right (hK K).2
        fun x => (j : ℕ∞) < x)
      (hY'.tendsto_cellChainMax (bigBox_lt K 0) (bigBox_lt K 1) (hK K).1 Set.inter_subset_right (hK K).2
        fun x => (j : ℕ∞) < x)
  have hnull : ∀ j : ℕ, NullMeasurableSet {ω | (j : ℕ∞) < longestChain (Y ω ∩ S)} P := fun j => by
    rw [setOf_lt_longestChain_eq_iUnion Y S j]
    exact NullMeasurableSet.iUnion fun K => hY.nullMeasurableSet_longestChain (bigBox_lt K 0) (bigBox_lt K 1)
      (hK K).1 Set.inter_subset_right (hK K).2 _
  have hnull' : ∀ j : ℕ, NullMeasurableSet {ω | (j : ℕ∞) < longestChain (Y' ω ∩ S)} P' := fun j => by
    rw [setOf_lt_longestChain_eq_iUnion Y' S j]
    exact NullMeasurableSet.iUnion fun K => hY'.nullMeasurableSet_longestChain (bigBox_lt K 0) (bigBox_lt K 1)
      (hK K).1 Set.inter_subset_right (hK K).2 _
  have hFm := aemeasurable_of_nullMeasurableSet_lt hnull
  have hFm' := aemeasurable_of_nullMeasurableSet_lt hnull'
  haveI := Measure.isProbabilityMeasure_map (μ := P) hFm
  haveI := Measure.isProbabilityMeasure_map (μ := P') hFm'
  refine ⟨hFm, hFm', measure_ext_of_Ioi fun j => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hFm MeasurableSet.of_discrete,
    Measure.map_apply_of_aemeasurable hFm' MeasurableSet.of_discrete]
  change P {ω | (j : ℕ∞) < longestChain (Y ω ∩ S)} = P' {ω | (j : ℕ∞) < longestChain (Y' ω ∩ S)}
  rw [setOf_lt_longestChain_eq_iUnion Y S j, setOf_lt_longestChain_eq_iUnion Y' S j,
    (monotone_setOf_lt_longestChain Y S j).measure_iUnion, (monotone_setOf_lt_longestChain Y' S j).measure_iUnion]
  exact iSup_congr (hEeq j)

/-! ## The change of variables -/

/-- The determinant of `L_Q^{-1} : (a, b) ↦ aw + bv` is `w × v`. -/
lemma det_qLinearEquiv {w v : Plane} (hc : cross w v ≠ 0) :
    LinearMap.det ((qLinearEquiv hc : Plane ≃ₗ[ℝ] Plane) : Plane →ₗ[ℝ] Plane) = cross w v := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, qLinearEquiv_apply, cross]
  ring

/-- `Lemma31ImageIntensityStep` holds (change of variables under the linear map `L_Q`, as in
`exists_map_poissonIntensity_qLinearMap`, with `|det L_Q^{-1}| = |w × v| = |v × w|`). -/
theorem lemma31ImageIntensityStep_holds : Lemma31ImageIntensityStep := by
  intro w v hc g _ _
  set e := qLinearEquiv hc with he
  set L := qLinearMap w v with hLdef
  have hL : ⇑e.symm = L := coe_qLinearEquiv_symm hc
  let em : Plane ≃ᵐ Plane := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hem : ⇑em = L := rfl
  have hLm : Measurable L := measurable_qLinearMap hc
  have hdet : LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane) ≠ 0 := e.symm.isUnit_det'.ne_zero
  have hvol : Measure.map L volume =
      ENNReal.ofReal |(LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane))⁻¹| • (volume : Measure Plane) := by
    rw [← hL]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hc' : |(LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane))⁻¹| = |cross v w| := by
    rw [LinearEquiv.det_coe_symm, inv_inv, he, det_qLinearEquiv hc, ← abs_neg]
    congr 1
    simp only [cross]
    ring
  set F : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (g (e z)) with hF
  ext S hS
  have h1 : ∫⁻ z in S, F z ∂(Measure.map L volume) = ∫⁻ x in L ⁻¹' S, F (L x) := by
    rw [← hem, MeasurableEquiv.restrict_map, lintegral_map_equiv]
  rw [Measure.map_apply hLm hS, poissonIntensity_apply _ _ (hLm hS), poissonIntensity_apply _ _ hS,
    Set.inter_univ, Set.inter_univ]
  calc ∫⁻ x in L ⁻¹' S, ENNReal.ofReal (g x) = ∫⁻ x in L ⁻¹' S, F (L x) := by
        congr 1
        funext x
        simp only [hF, ← hL, e.apply_symm_apply]
    _ = ∫⁻ z in S, F z ∂(Measure.map L volume) := h1.symm
    _ = ENNReal.ofReal |cross v w| * ∫⁻ z in S, F z := by
        rw [hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hc']
    _ = ∫⁻ z in S, ENNReal.ofReal (|cross v w| * g (z 0 • w + z 1 • v)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext z
        rw [ENNReal.ofReal_mul (abs_nonneg _)]
        simp only [hF, he, qLinearEquiv_apply]

/-! ## The results -/

/-- **Lemma 3.1, corrected** (`lemma:nds-change-of-variables`;
statement `Lemma31NDSChangeOfVariablesCorrectedStmt`), unconditional. -/
theorem lemma31Corrected : Lemma31NDSChangeOfVariablesCorrectedStmt.{u, u'} :=
  lemma31Corrected_of_steps lemma31LawStep_holds lemma31ImageIntensityStep_holds

/-- **Proposition 3.2** (`prop:nds-consistency`; statement
`Prop32NDSConsistencyStmt`: every `f ∈ L^∞_loc`, every coupling of the `X_{nf}`, all `v ∈ (0, ∞)²` and `x ∈ ℝ²` on
one event) from the literature input [Cal16, Theorem 3] (`LongestChainBoxInput`) alone, which is also the only input
of Proposition 3.1 (`prop31_of_input`). -/
theorem prop32 (hI : LongestChainBoxInput) : Prop32NDSConsistencyStmt.{u} :=
  prop32_of_steps (prop31FixedSetUpperStep_of_input hI prop31PoissonExistenceStep_holds
    prop31UpperComparisonStep_holds)

end ParetoPeeling
