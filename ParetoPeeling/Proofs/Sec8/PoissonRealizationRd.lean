import ParetoPeeling.Proofs.Sec1.Realization
import ParetoPeeling.Defs.HigherDim

/-! Finite nonatomic Poisson point process construction in Euclidean space. -/

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal InnerProductSpace

namespace ParetoPeeling

variable {d : ℕ}

theorem integral_prod_range_infinitePi_rd (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν] {h : (HigherDim.Space d) → ℂ}
    (hh : Measurable h) (n : ℕ) :
    ∫ Y, ∏ l ∈ Finset.range n, h (Y l) ∂(Measure.infinitePi fun _ : ℕ => ν) = (∫ y, h y ∂ν) ^ n := by
  have hmeas : Measurable fun y : Finset.range n → (HigherDim.Space d) => ∏ l, h (y l) :=
    Finset.measurable_prod _ fun l _ => hh.comp (measurable_pi_apply l)
  calc ∫ Y, ∏ l ∈ Finset.range n, h (Y l) ∂(Measure.infinitePi fun _ : ℕ => ν)
      = ∫ y, (∏ l : Finset.range n, h (y l))
          ∂((Measure.infinitePi fun _ : ℕ => ν).map (Finset.range n).restrict) := by
        rw [integral_map (Finset.measurable_restrict _).aemeasurable hmeas.aestronglyMeasurable]
        congr with Y
        exact (Finset.prod_coe_sort (Finset.range n) fun l => h (Y l)).symm
    _ = (∫ y, h y ∂ν) ^ n := by
        rw [Measure.infinitePi_map_restrict, integral_fintype_prod_eq_prod (fun _ : Finset.range n => h)]
        simp


namespace PoissonConstructionRd

/-- The sample space of Kingman's construction (Kingman 1993, Section 2.5, proof of the Existence Theorem) of the
Poisson processes: a number of points `N` and a sequence `(Y_l)` of positions. -/
abbrev Space (d : ℕ) : Type := ℕ × (ℕ → HigherDim.Space d)

/-- The law of the construction: `N` Poisson of mean `r`, independent of the i.i.d. sequence `(Y_l)` of law `ν`. -/
noncomputable def law (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν] : Measure (Space d) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)

instance (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (law r ν) := by
  unfold law; infer_instance

open Classical in
/-- The number `#{l < N | Y_l ∈ B}` of sample points falling in `B`. -/
noncomputable def count (B : Set (HigherDim.Space d)) (ω : (Space d)) : ℕ :=
  ((Finset.range ω.1).filter fun l => ω.2 l ∈ B).card

/-- The event that the positions `Y_l` are pairwise distinct. -/
def distinct : Set (Space d) := {ω | Pairwise fun i j => ω.2 i ≠ ω.2 j}

open Classical in
/-- The random set `{Y_l | l < N}` (the Poisson process for the mean measure `r • ν`) on the event
of pairwise distinct positions, and `∅` off it, a null event (`ae_mem_distinct`), so that `#(X ∩ B)` is exactly
measurable and a.s. equal to `count B`. -/
def points (ω : (Space d)) : Set (HigherDim.Space d) := if ω ∈ distinct then ω.2 '' Iio ω.1 else ∅

theorem measurable_count {B : Set (HigherDim.Space d)} (hB : MeasurableSet B) : Measurable (count B) := by
  classical
  refine measurable_from_prod_countable_right fun n => ?_
  have : (fun Y : ℕ → (HigherDim.Space d) => count B (n, Y)) =
      fun Y => ∑ l ∈ Finset.range n, if Y l ∈ B then 1 else 0 := by
    ext Y; rw [count, Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun l _ =>
    Measurable.ite (measurable_pi_apply l hB) measurable_const measurable_const

open Classical in
theorem count_cast (B : Set (HigherDim.Space d)) (ω : (Space d)) :
    (count B ω : ℝ) = ∑ l ∈ Finset.range ω.1, if ω.2 l ∈ B then (1 : ℝ) else 0 := by
  rw [count, Finset.card_filter]
  push_cast
  rfl

theorem measurableSet_distinct : MeasurableSet (distinct (d := d)) := by
  have : distinct = ⋂ i : ℕ, ⋂ j : ℕ, {ω : (Space d) | i = j ∨ ω.2 i ≠ ω.2 j} := by
    ext ω; simp [distinct, Pairwise, or_iff_not_imp_left]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, false_or]
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_snd)).compl

/-- The positions are a.s. pairwise distinct, since `ν` has no atoms. -/
theorem ae_mem_distinct (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0) :
    ∀ᵐ ω ∂(law r ν), ω ∈ distinct := by
  simp only [distinct, Pairwise, mem_setOf_eq]
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  suffices h : ∀ᵐ ω ∂(law r ν), ω.2 i ≠ ω.2 j from h.mono fun _ h _ => h
  rw [ae_iff]
  have hset : {ω : (Space d) | ¬ω.2 i ≠ ω.2 j} =
      univ ×ˢ ((fun Y : ℕ → (HigherDim.Space d) => (Y i, Y j)) ⁻¹' diagonal (HigherDim.Space d)) := by
    ext ω; simp
  rw [hset, law, Measure.prod_prod, ← Measure.map_apply (by fun_prop) measurableSet_diagonal,
    Measure.infinitePi_map_eval_prod hij, Measure.prod_apply measurableSet_diagonal]
  have : ∀ x : (HigherDim.Space d), Prod.mk x ⁻¹' diagonal (HigherDim.Space d) = {x} := fun x => by ext y; simp [eq_comm]
  simp [this, hna]

open Classical in
/-- On the event of pairwise distinct positions, `#(X ∩ B) = #{l < N | Y_l ∈ B}`; off it, `X = ∅`. -/
theorem encard_points_inter (B : Set (HigherDim.Space d)) (ω : (Space d)) :
    (points ω ∩ B).encard = if ω ∈ distinct then (count B ω : ℕ∞) else 0 := by
  unfold points
  split_ifs with hω
  · rw [← image_inter_preimage, InjOn.encard_image fun i _ j _ h => by_contra fun hij => hω hij h,
      count, ← encard_coe_eq_coe_finsetCard]
    congr 1
    ext l
    simp
  · simp

open Classical in
/-- For pairwise disjoint `B_j`, `exp(i ∑_j t_j 1_{B_j}(y)) = 1 + ∑_j 1_{B_j}(y) (e^{i t_j} - 1)`. -/
theorem exp_sum_indicator {k : ℕ} {B : Fin k → Set (HigherDim.Space d)} (hdisj : Pairwise (Function.onFun Disjoint B))
    (t : Fin k → ℝ) (y : (HigherDim.Space d)) :
    cexp (((∑ j, t j * if y ∈ B j then (1 : ℝ) else 0 : ℝ) : ℂ) * I) =
      1 + ∑ j, (B j).indicator (fun _ => cexp (t j * I) - 1) y := by
  by_cases hy : ∃ j, y ∈ B j
  · obtain ⟨j0, hj0⟩ := hy
    have hne : ∀ j, j ≠ j0 → y ∉ B j := fun j hj hyj => Set.disjoint_left.1 (hdisj hj) hyj hj0
    rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hne j hj]) (by simp),
      Finset.sum_eq_single j0 (fun j _ hj => by simp [hne j hj]) (by simp)]
    simp [hj0]
  · simp only [not_exists] at hy
    simp [hy]

open Classical in
/-- **Joint characteristic function of the counts.** For pairwise disjoint measurable `B_1, …, B_k`, the counts
`#{l < N | Y_l ∈ B_j}` have the joint characteristic function of independent Poisson variables of means
`r ν(B_j)`. -/
theorem charFun_count {k : ℕ} (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν]
    {B : Fin k → Set (HigherDim.Space d)} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (t : PiLp 2 fun _ : Fin k => ℝ) :
    charFun (((law r ν).map fun ω j => (count (B j) ω : ℝ)).map (WithLp.toLp 2)) t =
      ∏ j, charFun ((poissonMeasure (r * (ν (B j)).toNNReal)).map ((↑) : ℕ → ℝ)) (t j) := by
  have hcm : ∀ j, Measurable fun ω => (count (B j) ω : ℝ) := fun j =>
    Measurable.of_discrete.comp (measurable_count (hB j))
  have hcv : Measurable fun ω j => (count (B j) ω : ℝ) := measurable_pi_lambda _ hcm
  let g : (HigherDim.Space d) → ℂ := fun y => 1 + ∑ j, (B j).indicator (fun _ => cexp (t j * I) - 1) y
  have hg : Measurable g := measurable_const.add (Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (hB j))
  have hinner : ∀ ω : (Space d), ⟪WithLp.toLp 2 (fun j => (count (B j) ω : ℝ)), t⟫_ℝ =
      ∑ j, t j * (count (B j) ω : ℝ) := fun ω => by
    simp [PiLp.inner_apply, mul_comm]
  have hF : ∀ ω : (Space d), cexp ((∑ j, t j * (count (B j) ω : ℝ) : ℝ) * I) =
      ∏ l ∈ Finset.range ω.1, g (ω.2 l) := fun ω => by
    simp_rw [count_cast, Finset.mul_sum]
    rw [Finset.sum_comm, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun l _ => exp_sum_indicator hdisj (fun j => t j) (ω.2 l)
  have hFm : Measurable fun ω : (Space d) => cexp ((∑ j, t j * (count (B j) ω : ℝ) : ℝ) * I) := by
    fun_prop
  have hint : Integrable (fun ω : (Space d) => cexp ((∑ j, t j * (count (B j) ω : ℝ) : ℝ) * I))
      (law r ν) :=
    (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have hz : ∫ y, g y ∂ν = 1 + ∑ j, (ν.real (B j) : ℂ) * (cexp (t j * I) - 1) := by
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ =>
      (integrable_const _).indicator (hB j)), integral_finsetSum _ fun j _ =>
      (integrable_const _).indicator (hB j)]
    simp [integral_indicator_const _ (hB _), Complex.real_smul]
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hcv.aemeasurable (by fun_prop)]
  simp_rw [hinner]
  rw [law, integral_prod _ hint]
  simp_rw [hF, integral_prod_range_infinitePi_rd ν hg, integral_pow_poissonMeasure, hz,
    charFun_map_cast_poissonMeasure, ← Complex.exp_sum]
  congr 1
  rw [add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [measureReal_def, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
  push_cast
  ring

/-- The joint law of the counts of pairwise disjoint sets is the product of Poisson laws of means `r ν(B_j)`. -/
theorem map_count_eq_pi {k : ℕ} (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν]
    {B : Fin k → Set (HigherDim.Space d)} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    (law r ν).map (fun ω j => (count (B j) ω : ℝ)) =
      Measure.pi fun j => (poissonMeasure (r * (ν (B j)).toNNReal)).map ((↑) : ℕ → ℝ) :=
  charFun_eq_pi_iff.1 fun t => charFun_count r ν hB hdisj t

/-- The law of each count `#{l < N | Y_l ∈ B_j}` is Poisson of mean `r ν(B_j)`. -/
theorem map_count_eval {k : ℕ} (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν]
    {B : Fin k → Set (HigherDim.Space d)} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (j : Fin k) :
    (law r ν).map (fun ω => (count (B j) ω : ℝ)) =
      (poissonMeasure (r * (ν (B j)).toNNReal)).map ((↑) : ℕ → ℝ) := by
  have hcv : Measurable fun ω j => (count (B j) ω : ℝ) :=
    measurable_pi_lambda _ fun j => Measurable.of_discrete.comp (measurable_count (hB j))
  have h := congrArg (Measure.map (Function.eval j)) (map_count_eq_pi r ν hB hdisj)
  rwa [Measure.map_map (measurable_pi_apply j) hcv, (measurePreserving_eval _ j).map_eq] at h

/-- The recovery map `x ↦ ⌊x⌋₊` from real counts to `ℕ∞`-valued counts. -/
theorem measurable_natFloor_cast : Measurable fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℕ∞) :=
  Measurable.of_discrete.comp Nat.measurable_floor

/-- A.s., `#(X ∩ B) = #{l < N | Y_l ∈ B}`. -/
theorem encard_points_ae_eq (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0)
    (B : Set (HigherDim.Space d)) :
    (fun ω => (points ω ∩ B).encard) =ᵐ[law r ν]
      (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℕ∞)) ∘ fun ω => (count B ω : ℝ) := by
  filter_upwards [ae_mem_distinct r ν hna] with ω hω
  rw [encard_points_inter, if_pos hω, Function.comp_apply, Nat.floor_natCast]

/-- **Existence of the Poisson point process** of a finite non-atomic mean measure `r • ν` (`ν` a probability
measure): `X = {Y_l | l < N}` with `N` Poisson of mean `r` independent of the i.i.d. sequence `(Y_l)` of law `ν`. -/
theorem isPoissonPointProcess_points (r : ℝ≥0) (ν : Measure (HigherDim.Space d)) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) :
    HigherDim.IsPoissonPointProcess (law r ν) points ((r : ℝ≥0∞) • ν) where
  measurable_encard_inter B hB _ := by
    classical
    simp_rw [encard_points_inter]
    exact Measurable.ite measurableSet_distinct
      (Measurable.of_discrete.comp (measurable_count hB)) measurable_const
  hasLaw_encard_inter B hB _ := by
    classical
    have hcm : Measurable fun ω => (count B ω : ℝ) := Measurable.of_discrete.comp (measurable_count hB)
    have h1 : (law r ν).map (fun ω => (count B ω : ℝ)) =
        (poissonMeasure (r * (ν B).toNNReal)).map ((↑) : ℕ → ℝ) :=
      map_count_eval r ν (B := fun _ : Fin 1 => B) (fun _ => hB)
        (fun i j h => absurd (Subsingleton.elim i j) h) 0
    refine ⟨?_, ?_⟩
    · refine Measurable.aemeasurable ?_
      simp_rw [encard_points_inter]
      exact Measurable.ite measurableSet_distinct (Measurable.of_discrete.comp (measurable_count hB))
        measurable_const
    · rw [Measure.map_congr (encard_points_ae_eq r ν hna B), ← Measure.map_map measurable_natFloor_cast hcm,
        h1, Measure.map_map measurable_natFloor_cast Measurable.of_discrete]
      simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
      congr 1
      ext n
      simp
  iIndepFun_encard_inter k B hB _ hdisj := by
    have hcm : ∀ j, Measurable fun ω => (count (B j) ω : ℝ) := fun j =>
      Measurable.of_discrete.comp (measurable_count (hB j))
    have hind : iIndepFun (fun j ω => (count (B j) ω : ℝ)) (law r ν) := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun j => (hcm j).aemeasurable, map_count_eq_pi r ν hB hdisj]
      congr 1
      ext1 j
      exact (map_count_eval r ν hB hdisj j).symm
    exact (hind.comp (fun _ x => ((⌊x⌋₊ : ℕ) : ℕ∞)) fun _ => measurable_natFloor_cast).congr fun j =>
      (encard_points_ae_eq r ν hna (B j)).symm

end PoissonConstructionRd



variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem higherDim_poisson_empty (P : Measure Ω) [IsProbabilityMeasure P] :
    HigherDim.IsPoissonPointProcess P (fun _ => (∅ : Set (HigherDim.Space d))) 0 where
  measurable_encard_inter _ _ _ := by
    simp only [Set.empty_inter, Set.encard_empty]
    exact measurable_const
  hasLaw_encard_inter _ _ _ := by
    simp only [Set.empty_inter, Set.encard_empty, Measure.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, IsPoissonPointProcess.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero]
  iIndepFun_encard_inter _ _ _ _ _ := by
    simp only [Set.empty_inter, Set.encard_empty]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hS : ∀ i ∈ S, (0 : ℕ∞) ∈ sets i
    · have hU : (⋂ i ∈ S, (fun _ : Ω => (0 : ℕ∞)) ⁻¹' sets i) = Set.univ :=
        Set.eq_univ_of_forall fun ω => by simpa using hS
      rw [hU, measure_univ, Finset.prod_congr rfl fun i hi => by
        rw [Set.preimage_const_of_mem (hS i hi), measure_univ], Finset.prod_const_one]
    · push Not at hS
      obtain ⟨j, hj, h0⟩ := hS
      have hj' : (fun _ : Ω => (0 : ℕ∞)) ⁻¹' sets j = ∅ := Set.preimage_const_of_notMem h0
      rw [Finset.prod_eq_zero hj (by rw [hj', measure_empty])]
      exact measure_mono_null (Set.biInter_subset_of_mem hj) (by rw [hj', measure_empty])


variable {P : Measure Ω} {P' : Measure Ω'} {X : Ω → Set (HigherDim.Space d)} {μ : Measure (HigherDim.Space d)}

theorem higherDim_poisson_comp_measurePreserving (h : HigherDim.IsPoissonPointProcess P X μ) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) :
    HigherDim.IsPoissonPointProcess P' (X ∘ π) μ where
  measurable_encard_inter B hB hμB := (h.measurable_encard_inter B hB hμB).comp hπ.measurable
  hasLaw_encard_inter B hB hμB :=
    (h.hasLaw_encard_inter B hB hμB).comp ⟨hπ.measurable.aemeasurable, hπ.map_eq⟩
  iIndepFun_encard_inter k B hB hμB hdisj := by
    have hind := h.iIndepFun_encard_inter k B hB hμB hdisj
    have hmeas : ∀ i, Measurable fun ω => (X ω ∩ B i).encard := fun i =>
      h.measurable_encard_inter (B i) (hB i) (hμB i)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro S sets hsets
    have hpre : ∀ i, ((fun ω' => ((X ∘ π) ω' ∩ B i).encard) ⁻¹' sets i) =
        π ⁻¹' ((fun ω => (X ω ∩ B i).encard) ⁻¹' sets i) := fun i => rfl
    simp only [hpre, ← preimage_iInter₂]
    rw [hπ.measure_preimage (Finset.measurableSet_biInter S fun i hi =>
      hmeas i (hsets i hi)).nullMeasurableSet, hind S hsets]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hπ.measure_preimage (hmeas i (hsets i hi)).nullMeasurableSet]


/-- A finite, nonatomic intensity on `Space d` admits a Poisson point process. -/
theorem higherDim_poisson_existence (μ : Measure (HigherDim.Space d))
    [IsFiniteMeasure μ] (hna : ∀ x, μ {x} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Set (HigherDim.Space d)), HigherDim.IsPoissonPointProcess P X μ := by
  by_cases h0 : μ univ = 0
  · refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => ∅, ?_⟩
    rw [Measure.measure_univ_eq_zero.mp h0]
    exact higherDim_poisson_empty _
  · have htop : μ univ ≠ ⊤ := measure_ne_top μ univ
    let ν : Measure (HigherDim.Space d) := (μ univ)⁻¹ • μ
    have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel h0 htop]⟩
    have hμν : (((μ univ).toNNReal : NNReal) : ENNReal) • ν = μ := by
      rw [ENNReal.coe_toNNReal htop, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
    have hP := PoissonConstructionRd.isPoissonPointProcess_points (μ univ).toNNReal ν
      fun x => by simp [ν, hna x]
    rw [hμν] at hP
    exact ⟨_, _, _, inferInstance, _, hP⟩

/-- One probability space carries Poisson processes of intensity `n` on a bounded set. -/
theorem higherDim_poisson_realization {d : ℕ} (hd : 0 < d) (U : Set (HigherDim.Space d))
    (hUb : Bornology.IsBounded U) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Set (HigherDim.Space d)),
      ∀ n, HigherDim.IsPoissonPointProcess P (X n) (HigherDim.poissonIntensity U n) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : ∀ n : ℕ, IsFiniteMeasure (HigherDim.poissonIntensity U n) := by
    intro n
    rw [HigherDim.poissonIntensity, withDensity_const]
    haveI : IsFiniteMeasure ((volume : Measure (HigherDim.Space d)).restrict U) :=
      isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hna : ∀ n : ℕ, ∀ x, HigherDim.poissonIntensity U n {x} = 0 := by
    intro n x
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)
  choose Ω mΩ P hP X hX using fun n : ℕ => @higherDim_poisson_existence d (HigherDim.poissonIntensity U n) (hfin n) (hna n)
  let Q : Measure (Π n, Ω n) := Measure.infinitePi P
  refine ⟨(Π n, Ω n), inferInstance, Q, inferInstance, fun n ω => X n (ω n), fun n => ?_⟩
  exact higherDim_poisson_comp_measurePreserving (hX n) (measurePreserving_eval_infinitePi P n)

/-- A set-valued Poisson process cannot realize the positive atomic intensity in dimension zero. -/
theorem not_poisson_zero_dim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Set (HigherDim.Space 0)) :
    ¬ HigherDim.IsPoissonPointProcess P X (HigherDim.poissonIntensity univ 1) := by
  intro hX
  have hμ : HigherDim.poissonIntensity (univ : Set (HigherDim.Space 0)) 1 = Measure.dirac 0 := by
    simp [HigherDim.poissonIntensity, withDensity_const, volume_euclideanSpace_eq_dirac]
  have hlaw := hX.hasLaw_encard_inter univ MeasurableSet.univ (by rw [hμ]; simp)
  have hz : P {ω | (X ω ∩ univ).encard = (2 : ℕ∞)} = 0 := by
    have hempty : {ω | (X ω ∩ univ).encard = (2 : ℕ∞)} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, inter_univ]
      have hle : (X ω).encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr
        (fun _ _ _ _ => Subsingleton.elim _ _)
      intro h
      rw [h] at hle
      norm_num at hle
    rw [hempty, measure_empty]
  have heq := hlaw.measure_eq (p := fun k : ℕ∞ => k = 2) (MeasurableSet.of_discrete)
  rw [hz, hμ] at heq
  simp only [Measure.dirac_apply_of_mem (mem_univ _), ENNReal.toNNReal_one] at heq
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete)] at heq
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {k : ℕ∞ | k = 2} = {2} := by
    ext n
    change ((n : ℕ∞) = ((2 : ℕ) : ℕ∞)) ↔ n = 2
    exact ENat.coe_inj
  rw [hpre, poissonMeasure_singleton] at heq
  have hp : 0 < ENNReal.ofReal (Real.exp (-(1 : ℝ)) * (1 : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ)) := by positivity
  exact (ne_of_gt hp) heq.symm

/-- The unrestricted all-dimensions realization fails even for bounded measurable domains. -/
theorem not_poisson_realization_all_dimensions :
    ¬ (∀ (d : ℕ) (U : Set (HigherDim.Space d)), MeasurableSet U → Bornology.IsBounded U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → Set (HigherDim.Space d)),
        ∀ n, HigherDim.IsPoissonPointProcess P (X n) (HigherDim.poissonIntensity U n)) := by
  intro h
  have hb : Bornology.IsBounded (univ : Set (HigherDim.Space 0)) := by
    have hs : (univ : Set (HigherDim.Space 0)) = {0} := by
      ext x
      simp only [mem_univ, mem_singleton_iff, true_iff]
      exact Subsingleton.elim _ _
    rw [hs]
    exact Bornology.isBounded_singleton
  obtain ⟨Ω, m, P, hP, X, hX⟩ := h 0 univ MeasurableSet.univ hb
  exact not_poisson_zero_dim P (X 1) (hX 1)

end ParetoPeeling
