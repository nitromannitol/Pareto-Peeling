import ParetoPeeling.Defs.Plane

/-! # The random data: Poisson point processes (Section 1)

The paper models its data "via a Poisson process [Kingman], `X_{nf}`, of intensity `nf` in an open set `U`", where
"`f` is a bounded, strictly positive, continuous function in `U`" (for processes
on all of `ℝ²` the paper takes `0 ≤ f ∈ L^∞_loc(ℝ²)`).

* `IsPoissonPointProcess P X μ`: the random set `X : Ω → Set Plane` is a Poisson point process with mean measure `μ`
  on the probability space `(Ω, P)`, in Kingman's sense (Kingman, *Poisson processes*, 1993, Section 2.1): the counts
  `N(B) = #(X ∩ B)` of sets `B` of finite `μ`-measure are random variables with the Poisson law of mean `μ(B)`, and the
  counts of finitely many pairwise disjoint such sets are independent.
* `poissonIntensity U g`: the measure `g(x) dx` on `U`, so that "`X_{nf}` has intensity `nf` in `U`" is
  `IsPoissonPointProcess P X (poissonIntensity U (fun x => n * f x))`.
* `IsAdmissibleDensity U f`: the hypotheses on `f`.

Conventions.
* Counts are `ℕ∞`-valued (`Set.encard`, `ℕ∞` carries the discrete σ-algebra), so no junk value of `Set.ncard` on
  infinite sets is ever used; the Poisson law of mean `r` on `ℕ∞` is `(poissonMeasure r).map (↑)` (Mathlib's
  `Po(ℕ∞, r)`), which in particular forces the count to be a.s. finite (`IsPoissonPointProcess.ae_finite_inter`).
* `|B|` is `volume B`, Lebesgue measure on `Plane = EuclideanSpace ℝ (Fin 2)`.

Coupling across `n`. The paper never specifies the joint law of the sequence `(X_{nf})_{n ∈ ℕ}`, although its
almost-sure statements in `n` (Props. `prop:longest-chain-convergence`, `prop:nds-consistency`,
Lemmas `lemma:l-inf-estimate`, `lemma:boundary-continuity`, Props. `prop:subsolution`,
`prop:supersolution`, the convergence theorem, Lemma `lemma:box-growth`)
depend on it.
The statements therefore quantify over an *arbitrary* sequence `X : ℕ → Ω → Set Plane` on one probability space
such that each `X n` is an `IsPoissonPointProcess` of intensity `n f`. This is the strongest reading. The paper's
proofs use a specific coupling in places: the subadditive ergodic theorem and "the standard coupling of Poisson
processes", and the strong law of large numbers for a triangular array. Each of these can
be replaced by a bound for each fixed `n`, summable in `n` (for `ℓ(X_{nf} ∩ B)` a concentration inequality not given in
the paper), plus Borel-Cantelli, which holds for every coupling.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ParetoPeeling

/-- **Poisson point process** (Kingman's definition by counts; the paper's "Poisson process `X_{nf}` of intensity
`nf`", cited from [Kingman]). The random set `X : Ω → Set Plane` is a Poisson
point process with mean measure `μ` under `P` if, for every measurable `B ⊆ ℝ²` with `μ(B) < ∞`, the count
`N(B) = #(X ∩ B)` (an `ℕ∞`-valued function of `ω`) is measurable and has the Poisson law of mean `μ(B)`, and the counts
`N(B₁), …, N(B_k)` of pairwise disjoint measurable sets of finite `μ`-measure are independent.

`(μ B).toNNReal` is the true value `μ(B)` because `μ B < ∞` is assumed. The law equation forces `P` to be a probability
measure (`IsPoissonPointProcess.isProbabilityMeasure`) and every count `N(B)` with `μ(B) < ∞` to be a.s. finite
(`IsPoissonPointProcess.ae_finite_inter`). If `μ` is σ-finite (e.g. `poissonIntensity U g` with `g` locally bounded),
then a.s. local finiteness of `X`, `X ⊆ supp μ` a.s., and Kingman's condition `N(B) = ∞` a.s. when `μ(B) = ∞` all
follow, so they are not imposed separately. -/
structure IsPoissonPointProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Set Plane)
    (μ : Measure Plane) : Prop where
  /-- The count `N(B) = #(X ∩ B)` of a measurable set of finite mean measure is a random variable. -/
  measurable_encard_inter : ∀ B : Set Plane, MeasurableSet B → μ B < ∞ →
    Measurable fun ω => (X ω ∩ B).encard
  /-- The count `N(B)` has the Poisson law of mean `μ(B)`. -/
  hasLaw_encard_inter : ∀ B : Set Plane, MeasurableSet B → μ B < ∞ →
    HasLaw (fun ω => (X ω ∩ B).encard) ((poissonMeasure (μ B).toNNReal).map ((↑) : ℕ → ℕ∞)) P
  /-- The counts of finitely many pairwise disjoint measurable sets of finite mean measure are independent. -/
  iIndepFun_encard_inter : ∀ (k : ℕ) (B : Fin k → Set Plane), (∀ i, MeasurableSet (B i)) →
    (∀ i, μ (B i) < ∞) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i ω => (X ω ∩ B i).encard) P

/-- The **intensity measure** `g(x) dx` restricted to `U`: "a Poisson process of intensity `g` in `U`"
(with `g = nf`) is a Poisson point process with this mean measure.

`ENNReal.ofReal` clips negative values to `0`; it is exact wherever `g ≥ 0`, which is the case on `U` for `g = nf`
with `f` an `IsAdmissibleDensity` and on `ℝ²` (`U = Set.univ`) for the non-negative `f`. Values of
`g` outside `U` are never seen (the Lebesgue measure is restricted to `U`). -/
noncomputable def poissonIntensity (U : Set Plane) (g : Plane → ℝ) : Measure Plane :=
  (volume.restrict U).withDensity fun x => ENNReal.ofReal (g x)

/-- The hypotheses on the density `f`: "`f` is a bounded, strictly positive,
continuous function in `U`". Boundedness is the upper bound `f ≤ C` on `U`, since `f > 0` there. -/
def IsAdmissibleDensity (U : Set Plane) (f : Plane → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x ∈ U, f x ≤ C) ∧ (∀ x ∈ U, 0 < f x) ∧ ContinuousOn f U

namespace IsPoissonPointProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane} {μ : Measure Plane}

/-- The underlying measure of a Poisson point process is a probability measure (apply the law of `N(∅)`). -/
theorem isProbabilityMeasure (h : IsPoissonPointProcess P X μ) : IsProbabilityMeasure P :=
  (h.hasLaw_encard_inter ∅ MeasurableSet.empty (by simp)).isProbabilityMeasure

/-- The count `N(B)` of a measurable set of finite mean measure is a.s. finite. -/
theorem ae_finite_inter (h : IsPoissonPointProcess P X μ) {B : Set Plane} (hB : MeasurableSet B)
    (hμB : μ B < ∞) : ∀ᵐ ω ∂P, (X ω ∩ B).Finite := by
  have hlaw := h.hasLaw_encard_inter B hB hμB
  have h0 : P {ω | (X ω ∩ B).encard = ⊤} = 0 := by
    rw [hlaw.measure_eq (p := fun n : ℕ∞ => n = ⊤) (MeasurableSet.of_discrete),
      Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    convert measure_empty (μ := poissonMeasure (μ B).toNNReal)
    ext n
    simp
  rw [ae_iff]
  simpa [Set.encard_eq_top_iff] using h0

/-- The void probability: `P(X ∩ B = ∅) = exp(-μ(B))` for measurable `B` of finite mean measure (the "elementary
property of Poisson processes" used in `prop:LLN`). -/
theorem measure_inter_eq_empty (h : IsPoissonPointProcess P X μ) {B : Set Plane} (hB : MeasurableSet B)
    (hμB : μ B < ∞) : P {ω | X ω ∩ B = ∅} = ENNReal.ofReal (Real.exp (-(μ B).toReal)) := by
  have hlaw := h.hasLaw_encard_inter B hB hμB
  have hset : {ω | X ω ∩ B = ∅} = {ω | (X ω ∩ B).encard = 0} := by
    ext ω; simp [Set.encard_eq_zero]
  rw [hset, hlaw.measure_eq (p := fun n : ℕ∞ => n = 0) (MeasurableSet.of_discrete),
    Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {n : ℕ∞ | n = 0} = {0} := by
    ext n; simp
  rw [hpre, poissonMeasure_singleton]
  simp [ENNReal.coe_toNNReal_eq_toReal]

/-- The Poisson law of mean `0` is the Dirac mass at `0`. -/
theorem poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n => ?_
  rw [poissonMeasure_singleton]
  rcases n with _ | n <;> simp

/-- Consistency of the definition: the empty random set is a Poisson point process with mean measure `0`. -/
theorem isPoissonPointProcess_empty (P : Measure Ω) [IsProbabilityMeasure P] :
    IsPoissonPointProcess P (fun _ => (∅ : Set Plane)) 0 where
  measurable_encard_inter _ _ _ := by
    simp only [Set.empty_inter, Set.encard_empty]
    exact measurable_const
  hasLaw_encard_inter _ _ _ := by
    simp only [Set.empty_inter, Set.encard_empty, Measure.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, poissonMeasure_zero,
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

end IsPoissonPointProcess

/-- The intensity measure of a measurable set: `∫_{B ∩ U} g⁺(x) dx`. -/
theorem poissonIntensity_apply (U : Set Plane) (g : Plane → ℝ) {B : Set Plane} (hB : MeasurableSet B) :
    poissonIntensity U g B = ∫⁻ x in B ∩ U, ENNReal.ofReal (g x) := by
  rw [poissonIntensity, withDensity_apply _ hB, Measure.restrict_restrict hB]

/-- For a bounded `U` and an admissible density `f`, the intensity `nf` gives finite mass to every set, so
every count `N(B)` of `X_{nf}` is covered by `IsPoissonPointProcess`. -/
theorem IsAdmissibleDensity.poissonIntensity_lt_top {U : Set Plane} {f : Plane → ℝ}
    (hf : IsAdmissibleDensity U f) (hUb : Bornology.IsBounded U) (n : ℕ)
    (B : Set Plane) : poissonIntensity U (fun x => n * f x) B < ∞ := by
  obtain ⟨C, hC⟩ := hf.1
  refine (measure_mono (Set.subset_univ B)).trans_lt ?_
  rw [poissonIntensity_apply _ _ MeasurableSet.univ, Set.univ_inter]
  calc ∫⁻ x in U, ENNReal.ofReal (n * f x)
      ≤ ∫⁻ _ in U, ENNReal.ofReal (n * C) := by
        refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left (hC x hx) (Nat.cast_nonneg n)
    _ = ENNReal.ofReal (n * C) * volume U := setLIntegral_const U _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUb.measure_lt_top

end ParetoPeeling
