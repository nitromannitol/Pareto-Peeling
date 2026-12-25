import ParetoPeeling.Steps.Sec1.Thm11
import ParetoPeeling.Defs.PoissonExistence
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Function.Floor

/-! # The random model of Theorem 1.1: existence of the Poisson processes `X_{nf}`

Theorem 1.1 takes the solution `ū` from one realization of the
processes `X_{nf}`, so it needs one probability space carrying, for every `n`, a Poisson process of
intensity `nf` in `U` (the random model, "[Kingman]"). This is `Thm11PoissonRealizationStep`
(Steps/Sec1/Thm11.lean), proved here as `thm11PoissonRealizationStep`.

* `poissonExistence : PoissonExistenceInput` (Defs/PoissonExistence.lean): Kingman's existence theorem (Kingman,
  *Poisson processes*, 1993, Section 2.5) for a finite non-atomic mean measure `μ = r • ν` on `ℝ²`, `ν` a probability
  measure. Construction (`PoissonConstruction`): on `Ω = ℕ × (ℕ → ℝ²)` with the law `Po(r) ⊗ ν^ℕ`, the random set
  `X = {Y_l | l < N}`. Since `ν` has no atoms the `Y_l` are a.s. pairwise distinct (`ae_mem_distinct`), so
  `#(X ∩ B) = #{l < N | Y_l ∈ B}` a.s. For pairwise disjoint `B_1, …, B_k` the joint characteristic function of these
  counts is `exp(r(∫ h dν - 1)) = ∏_j exp(r ν(B_j)(e^{i t_j} - 1))` with `h = exp(i ∑_j t_j 1_{B_j})`
  (`charFun_count`: Fubini, independence of the `Y_l`, and the generating function of `Po(r)`), the joint
  characteristic function of independent Poisson variables of means `r ν(B_j)`. Uniqueness of characteristic
  functions (`charFun_eq_pi_iff`) gives the joint law (`map_count_eq_pi`), hence the Poisson laws and the
  independence of the counts (`isPoissonPointProcess_points`). This replaces the multinomial computation of the
  colouring theorem.
* `IsPoissonPointProcess.comp_measurePreserving`: a Poisson point process stays one when composed with a
  measure-preserving map of the underlying probability spaces.
* `thm11PoissonRealizationStep_of_input`: the step from the existence theorem. For each `n` it gives a Poisson process
  of mean measure `poissonIntensity U (nf)` (finite since `U` is bounded and `f` bounded, non-atomic since it is
  absolutely continuous with respect to Lebesgue measure) on its own probability space `(Ω_n, P_n)`; the product
  space `(Π n, Ω_n, ⊗ P_n)` (`Measure.infinitePi`) carries all of them through the coordinate projections
  (independent processes), lifted to the universe `Type u` by `ULift`.
-/

open MeasureTheory ProbabilityTheory Set

namespace ParetoPeeling

universe u

section Construction

open Complex
open scoped ENNReal NNReal InnerProductSpace

/-- The probability generating function of the Poisson law: `∑ₙ e^{-r} rⁿ/n! zⁿ = e^{r(z-1)}`. -/
theorem integral_pow_poissonMeasure (r : ℝ≥0) (z : ℂ) :
    ∫ n, z ^ n ∂(poissonMeasure r) = cexp (r * (z - 1)) := by
  rw [integral_poissonMeasure r]
  calc ∑' n : ℕ, (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) • z ^ n
      = ∑' n : ℕ, (Real.exp (-r) : ℂ) * (((r : ℂ) * z) ^ n / (n.factorial : ℂ)) := by
        congr with n
        rw [Complex.real_smul]
        push_cast
        ring
    _ = (Real.exp (-r) : ℂ) * cexp ((r : ℂ) * z) := by
        rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq, exp_eq_exp_ℂ]
    _ = cexp (r * (z - 1)) := by
        rw [ofReal_exp, ← Complex.exp_add]
        push_cast
        ring_nf

/-- Under the product measure `ν^ℕ`, the first `n` coordinates are independent with law `ν`:
`∫ ∏_{l < n} h(Y_l) dν^ℕ(Y) = (∫ h dν)ⁿ`. -/
theorem integral_prod_range_infinitePi (ν : Measure Plane) [IsProbabilityMeasure ν] {h : Plane → ℂ}
    (hh : Measurable h) (n : ℕ) :
    ∫ Y, ∏ l ∈ Finset.range n, h (Y l) ∂(Measure.infinitePi fun _ : ℕ => ν) = (∫ y, h y ∂ν) ^ n := by
  have hmeas : Measurable fun y : Finset.range n → Plane => ∏ l, h (y l) :=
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


namespace PoissonConstruction

/-- The sample space of Kingman's construction (Kingman 1993, Section 2.5, proof of the Existence Theorem) of the
Poisson processes: a number of points `N` and a sequence `(Y_l)` of positions. -/
abbrev Space : Type := ℕ × (ℕ → Plane)

/-- The law of the construction: `N` Poisson of mean `r`, independent of the i.i.d. sequence `(Y_l)` of law `ν`. -/
noncomputable def law (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν] : Measure Space :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)

instance (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν] : IsProbabilityMeasure (law r ν) := by
  unfold law; infer_instance

open Classical in
/-- The number `#{l < N | Y_l ∈ B}` of sample points falling in `B`. -/
noncomputable def count (B : Set Plane) (ω : Space) : ℕ :=
  ((Finset.range ω.1).filter fun l => ω.2 l ∈ B).card

/-- The event that the positions `Y_l` are pairwise distinct. -/
def distinct : Set Space := {ω | Pairwise fun i j => ω.2 i ≠ ω.2 j}

open Classical in
/-- The random set `{Y_l | l < N}` (the Poisson process for the mean measure `r • ν`) on the event
of pairwise distinct positions, and `∅` off it, a null event (`ae_mem_distinct`), so that `#(X ∩ B)` is exactly
measurable and a.s. equal to `count B`. -/
def points (ω : Space) : Set Plane := if ω ∈ distinct then ω.2 '' Iio ω.1 else ∅

theorem measurable_count {B : Set Plane} (hB : MeasurableSet B) : Measurable (count B) := by
  classical
  refine measurable_from_prod_countable_right fun n => ?_
  have : (fun Y : ℕ → Plane => count B (n, Y)) =
      fun Y => ∑ l ∈ Finset.range n, if Y l ∈ B then 1 else 0 := by
    ext Y; rw [count, Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun l _ =>
    Measurable.ite (measurable_pi_apply l hB) measurable_const measurable_const

open Classical in
theorem count_cast (B : Set Plane) (ω : Space) :
    (count B ω : ℝ) = ∑ l ∈ Finset.range ω.1, if ω.2 l ∈ B then (1 : ℝ) else 0 := by
  rw [count, Finset.card_filter]
  push_cast
  rfl

theorem measurableSet_distinct : MeasurableSet distinct := by
  have : distinct = ⋂ i : ℕ, ⋂ j : ℕ, {ω : Space | i = j ∨ ω.2 i ≠ ω.2 j} := by
    ext ω; simp [distinct, Pairwise, or_iff_not_imp_left]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, false_or]
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_snd)).compl

/-- The positions are a.s. pairwise distinct, since `ν` has no atoms. -/
theorem ae_mem_distinct (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0) :
    ∀ᵐ ω ∂(law r ν), ω ∈ distinct := by
  simp only [distinct, Pairwise, mem_setOf_eq]
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  suffices h : ∀ᵐ ω ∂(law r ν), ω.2 i ≠ ω.2 j from h.mono fun _ h _ => h
  rw [ae_iff]
  have hset : {ω : Space | ¬ω.2 i ≠ ω.2 j} =
      univ ×ˢ ((fun Y : ℕ → Plane => (Y i, Y j)) ⁻¹' diagonal Plane) := by
    ext ω; simp
  rw [hset, law, Measure.prod_prod, ← Measure.map_apply (by fun_prop) measurableSet_diagonal,
    Measure.infinitePi_map_eval_prod hij, Measure.prod_apply measurableSet_diagonal]
  have : ∀ x : Plane, Prod.mk x ⁻¹' diagonal Plane = {x} := fun x => by ext y; simp [eq_comm]
  simp [this, hna]

open Classical in
/-- On the event of pairwise distinct positions, `#(X ∩ B) = #{l < N | Y_l ∈ B}`; off it, `X = ∅`. -/
theorem encard_points_inter (B : Set Plane) (ω : Space) :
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
theorem exp_sum_indicator {k : ℕ} {B : Fin k → Set Plane} (hdisj : Pairwise (Function.onFun Disjoint B))
    (t : Fin k → ℝ) (y : Plane) :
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
theorem charFun_count {k : ℕ} (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    {B : Fin k → Set Plane} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (t : PiLp 2 fun _ : Fin k => ℝ) :
    charFun (((law r ν).map fun ω j => (count (B j) ω : ℝ)).map (WithLp.toLp 2)) t =
      ∏ j, charFun ((poissonMeasure (r * (ν (B j)).toNNReal)).map ((↑) : ℕ → ℝ)) (t j) := by
  have hcm : ∀ j, Measurable fun ω => (count (B j) ω : ℝ) := fun j =>
    Measurable.of_discrete.comp (measurable_count (hB j))
  have hcv : Measurable fun ω j => (count (B j) ω : ℝ) := measurable_pi_lambda _ hcm
  let g : Plane → ℂ := fun y => 1 + ∑ j, (B j).indicator (fun _ => cexp (t j * I) - 1) y
  have hg : Measurable g := measurable_const.add (Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (hB j))
  have hinner : ∀ ω : Space, ⟪WithLp.toLp 2 (fun j => (count (B j) ω : ℝ)), t⟫_ℝ =
      ∑ j, t j * (count (B j) ω : ℝ) := fun ω => by
    simp [PiLp.inner_apply, mul_comm]
  have hF : ∀ ω : Space, cexp ((∑ j, t j * (count (B j) ω : ℝ) : ℝ) * I) =
      ∏ l ∈ Finset.range ω.1, g (ω.2 l) := fun ω => by
    simp_rw [count_cast, Finset.mul_sum]
    rw [Finset.sum_comm, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun l _ => exp_sum_indicator hdisj (fun j => t j) (ω.2 l)
  have hFm : Measurable fun ω : Space => cexp ((∑ j, t j * (count (B j) ω : ℝ) : ℝ) * I) := by
    fun_prop
  have hint : Integrable (fun ω : Space => cexp ((∑ j, t j * (count (B j) ω : ℝ) : ℝ) * I))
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
  simp_rw [hF, integral_prod_range_infinitePi ν hg, integral_pow_poissonMeasure, hz,
    charFun_map_cast_poissonMeasure, ← Complex.exp_sum]
  congr 1
  rw [add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [measureReal_def, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
  push_cast
  ring

/-- The joint law of the counts of pairwise disjoint sets is the product of Poisson laws of means `r ν(B_j)`. -/
theorem map_count_eq_pi {k : ℕ} (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    {B : Fin k → Set Plane} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    (law r ν).map (fun ω j => (count (B j) ω : ℝ)) =
      Measure.pi fun j => (poissonMeasure (r * (ν (B j)).toNNReal)).map ((↑) : ℕ → ℝ) :=
  charFun_eq_pi_iff.1 fun t => charFun_count r ν hB hdisj t

/-- The law of each count `#{l < N | Y_l ∈ B_j}` is Poisson of mean `r ν(B_j)`. -/
theorem map_count_eval {k : ℕ} (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    {B : Fin k → Set Plane} (hB : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Function.onFun Disjoint B))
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
theorem encard_points_ae_eq (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0)
    (B : Set Plane) :
    (fun ω => (points ω ∩ B).encard) =ᵐ[law r ν]
      (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℕ∞)) ∘ fun ω => (count B ω : ℝ) := by
  filter_upwards [ae_mem_distinct r ν hna] with ω hω
  rw [encard_points_inter, if_pos hω, Function.comp_apply, Nat.floor_natCast]

/-- **Existence of the Poisson point process** of a finite non-atomic mean measure `r • ν` (`ν` a probability
measure): `X = {Y_l | l < N}` with `N` Poisson of mean `r` independent of the i.i.d. sequence `(Y_l)` of law `ν`. -/
theorem isPoissonPointProcess_points (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) :
    IsPoissonPointProcess (law r ν) points ((r : ℝ≥0∞) • ν) where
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

end PoissonConstruction

end Construction

/-- **Kingman's existence theorem** (`PoissonExistenceInput`, Kingman 1993, Section 2.5) for a finite non-atomic mean
measure `μ` on `ℝ²`: for `μ = 0` the empty random set (`IsPoissonPointProcess.isPoissonPointProcess_empty`), otherwise
`PoissonConstruction.isPoissonPointProcess_points` with `r = μ(ℝ²)` and `ν = μ / μ(ℝ²)`. -/
theorem poissonExistence : PoissonExistenceInput := by
  intro μ hμ hna
  by_cases h0 : μ univ = 0
  · refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => ∅, ?_⟩
    rw [Measure.measure_univ_eq_zero.mp h0]
    exact IsPoissonPointProcess.isPoissonPointProcess_empty _
  · have htop : μ univ ≠ ⊤ := measure_ne_top μ univ
    let ν : Measure Plane := (μ univ)⁻¹ • μ
    have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel h0 htop]⟩
    have hμν : (((μ univ).toNNReal : NNReal) : ENNReal) • ν = μ := by
      rw [ENNReal.coe_toNNReal htop, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
    have hP := PoissonConstruction.isPoissonPointProcess_points (μ univ).toNNReal ν
      fun x => by simp [ν, hna x]
    rw [hμν] at hP
    exact ⟨_, _, _, inferInstance, _, hP⟩

namespace IsPoissonPointProcess

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {X : Ω → Set Plane} {μ : Measure Plane}

/-- A Poisson point process composed with a measure-preserving map `π : (Ω', P') → (Ω, P)` is a Poisson point process
with the same mean measure: the counts of `X ∘ π` are those of `X` composed with `π`, so they have the same joint
laws. -/
theorem comp_measurePreserving (h : IsPoissonPointProcess P X μ) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) :
    IsPoissonPointProcess P' (X ∘ π) μ where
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

end IsPoissonPointProcess

/-- The intensity measure `g(x) dx` on `U` has no atoms: it is absolutely continuous with respect to Lebesgue
measure. -/
theorem poissonIntensity_singleton (U : Set Plane) (g : Plane → ℝ) (x : Plane) : poissonIntensity U g {x} = 0 :=
  withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x))

/-- **The random model of Theorem 1.1** (`Thm11PoissonRealizationStep`) from
Kingman's existence theorem (`PoissonExistenceInput`). For each `n` the input gives a Poisson process `X_n` of mean
measure `poissonIntensity U (nf)` on a probability space `(Ω_n, P_n)` (the measure is finite by
`IsAdmissibleDensity.poissonIntensity_lt_top` and has no atoms by `poissonIntensity_singleton`); on the product
`(Π n, Ω_n, ⊗ P_n)` (`Measure.infinitePi`, lifted to `Type u`), `ω ↦ X_n(ω_n)` is a Poisson process of the same mean
measure since the coordinate projection is measure-preserving (`measurePreserving_eval_infinitePi`). -/
theorem thm11PoissonRealizationStep_of_input (hK : PoissonExistenceInput) : Thm11PoissonRealizationStep.{u} := by
  intro U f _ hUb hf
  have hfin : ∀ n : ℕ, IsFiniteMeasure (poissonIntensity U fun x => (n : ℝ) * f x) := fun n =>
    ⟨hf.poissonIntensity_lt_top hUb n univ⟩
  choose Ω mΩ P hP X hX using fun n : ℕ => hK _ (hfin n) (poissonIntensity_singleton U _)
  let Q : Measure (Π n, Ω n) := Measure.infinitePi P
  have hdown : MeasurePreserving (ULift.down : ULift.{u} (Π n, Ω n) → Π n, Ω n) (Q.map ULift.up) Q :=
    ⟨measurable_down, by rw [Measure.map_map measurable_down measurable_up]; exact Measure.map_id⟩
  refine ⟨ULift.{u} (Π n, Ω n), inferInstance, Q.map ULift.up,
    Measure.isProbabilityMeasure_map measurable_up.aemeasurable, fun n ω => X n (ω.down n), fun n => ?_⟩
  exact (hX n).comp_measurePreserving ((measurePreserving_eval_infinitePi P n).comp hdown)

/-- **The random model of Theorem 1.1**: one probability space carrying, for every
`n`, a Poisson process of intensity `nf` in `U`. -/
theorem thm11PoissonRealizationStep : Thm11PoissonRealizationStep.{u} :=
  thm11PoissonRealizationStep_of_input poissonExistence

end ParetoPeeling
