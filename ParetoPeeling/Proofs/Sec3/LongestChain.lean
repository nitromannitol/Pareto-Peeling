import ParetoPeeling.Steps.Sec3.Prop31
import ParetoPeeling.Proofs.Sec1.Realization

/-! # Proposition 3.1: the fixed-set bounds from the literature input, by Borel-Cantelli

This file proves the two fixed-set steps of Proposition 3.1 from the
literature input `LongestChainBoxInput` (External/LongestChainBox.lean; [Cal16, Theorem 3], `d = 2`, `c₂ = 2`) and the
Poisson-process steps of Steps/Sec3/Prop31.lean, for an ARBITRARY coupling of the processes `X_{nf}`:

* `prop31FixedSetUpperStep_of_input`: for a measurable `S ⊆ R = [a, b]` with `f ≤ c` a.e. on `S`, each `X_{(n+1)f} ∩ S`
  is compared (`Prop31UpperComparisonStep`) with a Poisson process `Y_n` of constant intensity `t_n = (n+1) c |R|` in
  `[0,1]²`; the tail `P(ℓ(X_{(n+1)f} ∩ S) > (2 √(c|R|) + ε) √(n+1))` is at most
  `P(|t_n^{-1/2} ℓ(Y_n ∩ [0,1]²) - 2| > ε')`, which is summable by complete convergence ([Cal16, Theorem 3];
  `t_n` satisfies (eq:seqreq) by `summable_exp_neg_mul_sqrt`), and Borel-Cantelli gives the almost-sure bound;
* `prop31FixedBoxLowerStep_of_input`: the same for the lower tail, with `Prop31LowerComparisonStep`;
* `prop31_of_input_steps`: Proposition 3.1 (`Prop31LongestChainStmt`) from the input and the Poisson-process steps.

The processes `Y_n` live on the probability space of `Prop31PoissonExistenceStep`; only the law of each `X_{nf}` is
used, which is why no coupling across `n` is needed.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ParetoPeeling

universe u

lemma isCompact_rect (a b : Plane) : IsCompact (rect a b) := by
  have h : rect a b =
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹' Set.Icc (WithLp.ofLp a) (WithLp.ofLp b) := by
    ext z
    simp [rect, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
    tauto
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_Icc

/-- `ofReal x < ℓ` gives `⌈x⌉₊ ≤ ℓ`. -/
lemma natCeil_le_of_ofReal_lt {x : ℝ} {m : ℕ∞} (h : ENNReal.ofReal x < (m : ℝ≥0∞)) :
    ((⌈x⌉₊ : ℕ) : ℕ∞) ≤ m := by
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff'] at h
    exact_mod_cast Nat.ceil_le.2 h.1.le

/-- `ℓ < ofReal y` gives `ℓ ≤ ⌊y⌋₊`. -/
lemma le_natFloor_of_lt_ofReal {y : ℝ} {m : ℕ∞} (h : (m : ℝ≥0∞) < ENNReal.ofReal y) :
    m ≤ ((⌊y⌋₊ : ℕ) : ℕ∞) := by
  induction m using ENat.recTopCoe with
  | top => simp at h
  | coe m =>
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff'] at h
    exact_mod_cast Nat.le_floor h.1.le

/-- Real-number core of the upper tail: `m ≥ (2σ + ε) ρ` forces `|m/(σρ) - 2| ≥ ε/σ > ε'`. -/
lemma lt_abs_sub_two_of_ge {m σ ρ ε ε' : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hε : 0 < ε) (hε' : ε' ≤ ε / (2 * σ))
    (hm : (2 * σ + ε) * ρ ≤ m) : ε' < |m / (σ * ρ) - 2| := by
  have h1 : 2 + ε / σ ≤ m / (σ * ρ) := by
    rw [le_div_iff₀ (mul_pos hσ hρ)]
    have : (2 + ε / σ) * (σ * ρ) = (2 * σ + ε) * ρ := by field_simp
    linarith
  have h2 : ε / (2 * σ) < ε / σ := div_lt_div_of_pos_left hε hσ (by linarith)
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- Real-number core of the lower tail: `m ≤ (2σ - ε) ρ` forces `|m/(σρ) - 2| ≥ ε/σ > ε'`. -/
lemma lt_abs_sub_two_of_le {m σ ρ ε ε' : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hε : 0 < ε) (hε' : ε' ≤ ε / (2 * σ))
    (hm : m ≤ (2 * σ - ε) * ρ) : ε' < |m / (σ * ρ) - 2| := by
  have h1 : m / (σ * ρ) ≤ 2 - ε / σ := by
    rw [div_le_iff₀ (mul_pos hσ hρ)]
    have : (2 - ε / σ) * (σ * ρ) = (2 * σ - ε) * ρ := by field_simp
    linarith
  have h2 : ε / (2 * σ) < ε / σ := div_lt_div_of_pos_left hε hσ (by linarith)
  rw [abs_sub_comm]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The constant intensities `t_n = (n+1) c V` (`V = |R|`) of the comparison processes: positive, strictly increasing,
and satisfying condition (eq:seqreq) of [Cal16, Theorem 3]. -/
lemma comparison_intensities {c V : ℝ} (hc : 0 < c) (hV : 0 < V) :
    StrictMono (fun n : ℕ => ((n : ℝ) + 1) * c * V) ∧ (∀ n : ℕ, 0 < ((n : ℝ) + 1) * c * V) ∧
      ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ => Real.exp (-(ε * Real.sqrt (((n : ℝ) + 1) * c * V))) := by
  refine ⟨fun m n hmn => ?_, fun n => by positivity, fun ε hε => ?_⟩
  · have : (m : ℝ) < n := by exact_mod_cast hmn
    have hcV := mul_pos hc hV
    simp only
    nlinarith
  · exact (summable_exp_neg_mul_sqrt hε (mul_pos hc hV)).congr fun n => by ring_nf

/-- `√(t_n) = √(cV) √(n+1)`. -/
lemma sqrt_comparison_intensity {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (n : ℕ) :
    Real.sqrt (((n : ℝ) + 1) * c * V) = Real.sqrt (c * V) * Real.sqrt (((n + 1 : ℕ) : ℝ)) := by
  rw [← Real.sqrt_mul (mul_pos hc hV).le]
  push_cast
  ring_nf

/-- **Fixed-set upper bound** (`Prop31FixedSetUpperStep`) from the literature input, by Borel-Cantelli. -/
theorem prop31FixedSetUpperStep_of_input (hI : LongestChainBoxInput) (hE : Prop31PoissonExistenceStep)
    (hC : Prop31UpperComparisonStep.{u}) : Prop31FixedSetUpperStep.{u} := by
  intro f hf0 hfL Ω _ P _ X hX a b c ε h0 h1 hc hε S hS hSsub hSf
  have hV : 0 < (b 0 - a 0) * (b 1 - a 1) := mul_pos (sub_pos.2 h0) (sub_pos.2 h1)
  obtain ⟨htmono, htpos, htsum⟩ := comparison_intensities hc hV
  set σ := Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hc hV)
  obtain ⟨Ω', _, P', Y, hY⟩ := hE _ fun n => (htpos n).le
  haveI := (hY 0).isProbabilityMeasure
  set ε' := min 1 (ε / (2 * σ)) with hε'
  have hε'pos : 0 < ε' := lt_min one_pos (by positivity)
  have hsum := hI _ htmono htpos htsum Ω' P' Y hY ε' hε'pos
  -- the intensity of `X_{(n+1)f}` is at most `(n+1) c` on `S`
  have hμ : ∀ n : ℕ, ∀ A : Set Plane, MeasurableSet A →
      poissonIntensity Set.univ (fun x => ((n + 1 : ℕ) : ℝ) * f x) (A ∩ S) ≤
        ENNReal.ofReal (((n : ℝ) + 1) * c) * volume (A ∩ S) := by
    intro n A hA
    simp only [poissonIntensity, Measure.restrict_univ]
    rw [withDensity_apply _ (hA.inter hS), ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hSf] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  set E : ℕ → Set Ω := fun n =>
    {ω | ENNReal.ofReal ((2 * σ + ε) * Real.sqrt n) < (longestChain (X n ω ∩ S) : ℝ≥0∞)} with hEdef
  have hE_le : ∀ n : ℕ, P (E (n + 1)) ≤ P' {ω | ε' < |(longestChain (Y n ω ∩ rect 0 (pt 1 1)) : ℝ≥0∞).toReal /
      Real.sqrt (((n : ℝ) + 1) * c * ((b 0 - a 0) * (b 1 - a 1))) - 2|} := by
    intro n
    have hcomp := hC Ω P (X (n + 1)) _ (hX (n + 1)) Ω' P' (Y n) a b (((n : ℝ) + 1) * c) h0 h1 (by positivity)
      (hY n) S hS hSsub (hμ n) ⌈(2 * σ + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ))⌉₊
    refine le_trans (measure_mono fun ω hω => natCeil_le_of_ofReal_lt hω) (hcomp.trans (measure_mono ?_))
    intro ω' hω'
    simp only [Set.mem_setOf_eq] at hω' ⊢
    rw [sqrt_comparison_intensity hc hV n, ← hσ]
    have hρ : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
    generalize longestChain (Y n ω' ∩ rect 0 (pt 1 1)) = L at hω' ⊢
    induction L using ENat.recTopCoe with
    | top =>
      simp only [ENat.toENNReal_top, ENNReal.toReal_top, zero_div, zero_sub, abs_neg]
      rw [abs_of_pos two_pos]
      exact lt_of_le_of_lt (min_le_left _ _) one_lt_two
    | coe m =>
      simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]
      have hkm : ⌈(2 * σ + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ))⌉₊ ≤ m := by exact_mod_cast hω'
      exact lt_abs_sub_two_of_ge hσpos hρ hε (min_le_right _ _)
        ((Nat.le_ceil _).trans (by exact_mod_cast hkm))
  have hsumE : ∑' n, P (E n) ≠ ⊤ :=
    tsum_ne_top_of_tsum_succ_ne_top (measure_ne_top P _)
      (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hE_le))
  filter_upwards [ae_eventually_notMem hsumE] with ω hω
  filter_upwards [hω] with n hn
  exact not_lt.1 hn

/-- **Fixed-box lower bound** (`Prop31FixedBoxLowerStep`) from the literature input, by Borel-Cantelli. -/
theorem prop31FixedBoxLowerStep_of_input (hI : LongestChainBoxInput) (hE : Prop31PoissonExistenceStep)
    (hC : Prop31LowerComparisonStep.{u}) : Prop31FixedBoxLowerStep.{u} := by
  intro f hf0 hfL Ω _ P _ X hX a b c ε h0 h1 hc hε hcf
  have hV : 0 < (b 0 - a 0) * (b 1 - a 1) := mul_pos (sub_pos.2 h0) (sub_pos.2 h1)
  set σ := Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hc hV)
  -- the trivial case `2 √(c|R|) ≤ ε`
  rcases le_or_gt (2 * σ) ε with hσε | hσε
  · refine ae_of_all _ fun ω => Eventually.of_forall fun n => ?_
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))]
    exact zero_le
  obtain ⟨htmono, htpos, htsum⟩ := comparison_intensities hc hV
  obtain ⟨Ω', _, P', Y, hY⟩ := hE _ fun n => (htpos n).le
  haveI := (hY 0).isProbabilityMeasure
  set ε' := min 1 (ε / (2 * σ)) with hε'
  have hε'pos : 0 < ε' := lt_min one_pos (by positivity)
  have hsum := hI _ htmono htpos htsum Ω' P' Y hY ε' hε'pos
  haveI : IsFiniteMeasure (volume.restrict (rect a b)) :=
    isFiniteMeasure_restrict.2 (isCompact_rect a b).measure_lt_top.ne
  have hRm : MeasurableSet (rect a b) := (isClosed_rect a b).measurableSet
  -- the intensity of `X_{(n+1)f}` is finite on `R` and at least `(n+1) c` there
  have hfin : ∀ n : ℕ, poissonIntensity Set.univ (fun x => ((n + 1 : ℕ) : ℝ) * f x) (rect a b) < ⊤ := by
    intro n
    have hint : Integrable (fun x => ((n + 1 : ℕ) : ℝ) * f x) (volume.restrict (rect a b)) :=
      ((hfL _ (isCompact_rect a b)).integrable le_top).const_mul _
    simp only [poissonIntensity, Measure.restrict_univ]
    rw [withDensity_apply _ hRm]
    exact hint.lintegral_lt_top
  have hμ : ∀ n : ℕ, ∀ A : Set Plane, MeasurableSet A → A ⊆ rect a b →
      ENNReal.ofReal (((n : ℝ) + 1) * c) * volume A ≤
        poissonIntensity Set.univ (fun x => ((n + 1 : ℕ) : ℝ) * f x) A := by
    intro n A hA hAR
    simp only [poissonIntensity, Measure.restrict_univ]
    rw [withDensity_apply _ hA, ← setLIntegral_const]
    refine setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (hcf x (hAR hx)) (by positivity)
  set E : ℕ → Set Ω := fun n =>
    {ω | (longestChain (X n ω ∩ rect a b) : ℝ≥0∞) < ENNReal.ofReal ((2 * σ - ε) * Real.sqrt n)} with hEdef
  have hE_le : ∀ n : ℕ, P (E (n + 1)) ≤ P' {ω | ε' < |(longestChain (Y n ω ∩ rect 0 (pt 1 1)) : ℝ≥0∞).toReal /
      Real.sqrt (((n : ℝ) + 1) * c * ((b 0 - a 0) * (b 1 - a 1))) - 2|} := by
    intro n
    have hcomp := hC Ω P (X (n + 1)) _ (hX (n + 1)) Ω' P' (Y n) a b (((n : ℝ) + 1) * c) h0 h1 (by positivity)
      (hY n) (hfin n) (hμ n) ⌊(2 * σ - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ))⌋₊
    refine le_trans (measure_mono fun ω hω => le_natFloor_of_lt_ofReal hω) (hcomp.trans (measure_mono ?_))
    intro ω' hω'
    simp only [Set.mem_setOf_eq] at hω' ⊢
    rw [sqrt_comparison_intensity hc hV n, ← hσ]
    have hρ : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
    generalize longestChain (Y n ω' ∩ rect 0 (pt 1 1)) = L at hω' ⊢
    induction L using ENat.recTopCoe with
    | top => simp at hω'
    | coe m =>
      simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]
      have hkm : m ≤ ⌊(2 * σ - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ))⌋₊ := by exact_mod_cast hω'
      exact lt_abs_sub_two_of_le hσpos hρ hε (min_le_right _ _)
        ((Nat.cast_le.2 hkm).trans (Nat.floor_le (by positivity)))
  have hsumE : ∑' n, P (E n) ≠ ⊤ :=
    tsum_ne_top_of_tsum_succ_ne_top (measure_ne_top P _)
      (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hE_le))
  filter_upwards [ae_eventually_notMem hsumE] with ω hω
  filter_upwards [hω] with n hn
  exact not_lt.1 hn

/-- **Proposition 3.1** (`Prop31LongestChainStmt`, arbitrary coupling) from the literature input [Cal16, Theorem 3]
and the Poisson-process steps (existence, upper and lower comparison of laws, no ties). -/
theorem prop31_of_input_steps (hI : LongestChainBoxInput) (hE : Prop31PoissonExistenceStep)
    (hCu : Prop31UpperComparisonStep.{u}) (hCl : Prop31LowerComparisonStep.{u}) (hT : Prop31NoTiesStep.{u}) :
    Prop31LongestChainStmt.{u} :=
  prop31_of_steps (prop31FixedSetUpperStep_of_input hI hE hCu) (prop31FixedBoxLowerStep_of_input hI hE hCl) hT

/-! ## The no-ties step -/

/-- `P(N ≥ 2) ≤ r²` for a Poisson variable `N` of mean `r`: `1 - e^{-r}(1 + r) ≤ r²` since `e^{-r} ≥ 1 - r`. -/
lemma poissonMeasure_two_le_le (r : ℝ≥0) : Po(r) {n | 2 ≤ n} ≤ ENNReal.ofReal ((r : ℝ) ^ 2) := by
  have hset : {n : ℕ | 2 ≤ n} = ({0, 1} : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have h01 : Po(r).real ({0, 1} : Set ℕ) = Real.exp (-r) + Real.exp (-r) * r := by
    rw [Set.insert_eq, measureReal_union (by simp) (measurableSet_singleton 1), poissonMeasure_real_singleton,
      poissonMeasure_real_singleton]
    simp
  rw [← ofReal_measureReal (measure_ne_top _ _), hset, measureReal_compl (by measurability), probReal_univ, h01]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.add_one_le_exp (-(r : ℝ))
  have hr : (0 : ℝ) ≤ r := r.2
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + r)]

/-- For a Poisson point process, `P(N(S) ≥ 2) ≤ μ(S)²`. -/
lemma IsPoissonPointProcess.measure_two_le_encard_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Set Plane} {μ : Measure Plane} (h : IsPoissonPointProcess P Y μ) {S : Set Plane}
    (hS : MeasurableSet S) (hμS : μ S < ⊤) :
    P {ω | 2 ≤ (Y ω ∩ S).encard} ≤ ENNReal.ofReal ((μ S).toReal ^ 2) := by
  rw [(h.hasLaw_encard_inter S hS hμS).measure_eq (p := fun k : ℕ∞ => 2 ≤ k) (.of_discrete),
    Measure.map_apply (measurable_from_nat) (.of_discrete)]
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {k : ℕ∞ | 2 ≤ k} = {n : ℕ | 2 ≤ n} := by
    ext n
    simp
  rw [hpre]
  exact poissonMeasure_two_le_le _

/-- Auxiliary strip (not a paper object) for the no-ties step: `{z ∈ [-m, m]² | N z_i ∈ [j, j+1)}`. -/
def tieStrip (i : Fin 2) (m N : ℕ) (j : ℤ) : Set Plane :=
  rect (pt (-m) (-m)) (pt m m) ∩ {z | (N : ℝ) * z i ∈ Set.Ico (j : ℝ) (j + 1)}

lemma measurableSet_tieStrip (i : Fin 2) (m N : ℕ) (j : ℤ) : MeasurableSet (tieStrip i m N j) :=
  (isClosed_rect _ _).measurableSet.inter
    ((show Measurable fun z : Plane => (N : ℝ) * z i by fun_prop) measurableSet_Ico)

lemma volume_tieStrip_le (i : Fin 2) (m : ℕ) {N : ℕ} (hN : 0 < N) (j : ℤ) :
    volume (tieStrip i m N j) ≤ ENNReal.ofReal (2 * m / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hI : ∀ x : ℝ, (N : ℝ) * x ∈ Set.Ico (j : ℝ) (j + 1) → x ∈ Set.Icc ((j : ℝ) / N) ((j + 1) / N) := by
    intro x hx
    refine ⟨(div_le_iff₀ hNr).2 (by linarith [hx.1]), (le_div_iff₀ hNr).2 (by linarith [hx.2])⟩
  have hvol : volume (Set.Icc ((j : ℝ) / N) ((j + 1) / N)) * volume (Set.Icc (-(m : ℝ)) m) =
      ENNReal.ofReal (2 * m / N) := by
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by rw [sub_nonneg]; gcongr; linarith)]
    congr 1
    field_simp
    ring
  fin_cases i
  · refine le_trans (measure_mono fun z hz => ?_) ((volume_coordBox measurableSet_Icc measurableSet_Icc).trans
      hvol).le
    obtain ⟨hzR, hzS⟩ := hz
    simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq] at hzR
    exact ⟨hI _ hzS, hzR.2.2.1, hzR.2.2.2⟩
  · refine le_trans (measure_mono fun z hz => ?_) ((volume_coordBox measurableSet_Icc measurableSet_Icc).trans
      ((mul_comm _ _).trans hvol)).le
    obtain ⟨hzR, hzS⟩ := hz
    simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq] at hzR
    exact ⟨⟨hzR.1, hzR.2.1⟩, hI _ hzS⟩

/-- **No ties in a box**: for a Poisson process with mean measure `μ ≤ C · Lebesgue` on `[-m, m]²`, almost surely no two
distinct points of `[-m, m]²` share their `i`-th coordinate. For each `N ≥ 1` such a pair lies in one of the
`2mN + 1` strips `tieStrip i m N j`, whose count is `≥ 2` with probability `≤ (2Cm/N)²`; the union bound gives
`≤ (2m+1)(2Cm)²/N → 0`. -/
lemma IsPoissonPointProcess.measure_tie_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Set Plane} {μ : Measure Plane} (h : IsPoissonPointProcess P Y μ) (i : Fin 2) (m : ℕ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ A : Set Plane, MeasurableSet A → A ⊆ rect (pt (-m) (-m)) (pt m m) →
      μ A ≤ ENNReal.ofReal C * volume A) :
    P {ω | ∃ x ∈ Y ω, ∃ y ∈ Y ω, x ∈ rect (pt (-m) (-m)) (pt m m) ∧ y ∈ rect (pt (-m) (-m)) (pt m m) ∧
      x ≠ y ∧ x i = y i} = 0 := by
  set Bad := {ω | ∃ x ∈ Y ω, ∃ y ∈ Y ω, x ∈ rect (pt (-m) (-m)) (pt m m) ∧ y ∈ rect (pt (-m) (-m)) (pt m m) ∧
      x ≠ y ∧ x i = y i} with hBad
  have hbound : ∀ N : ℕ, 0 < N → P Bad ≤ ENNReal.ofReal ((2 * m + 1) * (2 * C * m) ^ 2 / N) := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set F : Finset ℤ := Finset.Icc (-((m : ℤ) * N)) ((m : ℤ) * N) with hF
    have hμS : ∀ j, μ (tieStrip i m N j) ≤ ENNReal.ofReal (2 * C * m / N) := fun j => by
      refine (hC _ (measurableSet_tieStrip i m N j) Set.inter_subset_left).trans ?_
      rw [show 2 * C * m / N = C * (2 * m / N) by ring, ENNReal.ofReal_mul hC0]
      gcongr
      exact volume_tieStrip_le i m hN j
    have hsub : Bad ⊆ ⋃ j ∈ F, {ω | 2 ≤ (Y ω ∩ tieStrip i m N j).encard} := by
      rintro ω ⟨x, hx, y, hy, hxK, hyK, hne, hxy⟩
      have hxi : -(m : ℝ) ≤ x i ∧ x i ≤ m := by
        have h' := hxK
        simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq] at h'
        fin_cases i
        · exact ⟨h'.1, h'.2.1⟩
        · exact ⟨h'.2.2.1, h'.2.2.2⟩
      have hjF : ⌊(N : ℝ) * x i⌋ ∈ F := by
        rw [hF, Finset.mem_Icc]
        constructor
        · exact Int.le_floor.2 (by push_cast; nlinarith [hxi.1])
        · exact (Int.floor_mono (show (N : ℝ) * x i ≤ ((m * N : ℤ) : ℝ) by push_cast; nlinarith [hxi.2])).trans
            (Int.floor_intCast _).le
      have hxS : x ∈ tieStrip i m N ⌊(N : ℝ) * x i⌋ := ⟨hxK, Int.floor_le _, Int.lt_floor_add_one _⟩
      have hyS : y ∈ tieStrip i m N ⌊(N : ℝ) * x i⌋ := by
        refine ⟨hyK, ?_⟩
        show (N : ℝ) * y i ∈ Set.Ico (⌊(N : ℝ) * x i⌋ : ℝ) (⌊(N : ℝ) * x i⌋ + 1)
        rw [← hxy]
        exact hxS.2
      refine Set.mem_biUnion hjF ?_
      show 2 ≤ (Y ω ∩ tieStrip i m N ⌊(N : ℝ) * x i⌋).encard
      calc (2 : ℕ∞) = ({x, y} : Set Plane).encard := (Set.encard_pair hne).symm
        _ ≤ _ := Set.encard_le_encard (show ({x, y} : Set Plane) ⊆ Y ω ∩ tieStrip i m N ⌊(N : ℝ) * x i⌋ from
          Set.insert_subset_iff.2 ⟨⟨hx, hxS⟩, Set.singleton_subset_iff.2 ⟨hy, hyS⟩⟩)
    have hcard : ((F.card : ℕ) : ℝ) ≤ (2 * m + 1) * N := by
      have h1 : ((F.card : ℕ) : ℤ) = 2 * m * N + 1 := by
        have hmN := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg N)
        rw [hF, Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
        ring
      have h2 : ((F.card : ℕ) : ℝ) = 2 * m * N + 1 := by exact_mod_cast h1
      rw [h2]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    calc P Bad ≤ ∑ j ∈ F, P {ω | 2 ≤ (Y ω ∩ tieStrip i m N j).encard} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ j ∈ F, ENNReal.ofReal ((2 * C * m / N) ^ 2) := Finset.sum_le_sum fun j _ =>
          (h.measure_two_le_encard_le (measurableSet_tieStrip i m N j)
            ((hμS j).trans_lt ENNReal.ofReal_lt_top)).trans (ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ ENNReal.toReal_nonneg
                (ENNReal.toReal_le_of_le_ofReal (by positivity) (hμS j)) 2))
      _ = ENNReal.ofReal (F.card * (2 * C * m / N) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := ((F.card : ℕ) : ℝ)) (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 * m + 1) * (2 * C * m) ^ 2 / N) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (F.card : ℝ) * (2 * C * m / N) ^ 2 ≤ ((2 * m + 1) * N) * (2 * C * m / N) ^ 2 := by gcongr
            _ = (2 * m + 1) * (2 * C * m) ^ 2 / N := by field_simp
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * m + 1) * (2 * C * m) ^ 2 / ε)
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hN0 : 0 < N := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hN)
  refine (hbound N hN0).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_lt_iff₀ hεr] at hN
  rw [div_le_iff₀ (by exact_mod_cast hN0)]
  linarith

/-- **`Prop31NoTiesStep` holds**: a.s. no two distinct points of a Poisson process with locally bounded density share a
coordinate (`IsPoissonPointProcess.measure_tie_eq_zero` on the boxes `[-m, m]²`, both coordinates). -/
theorem prop31NoTiesStep_holds : Prop31NoTiesStep.{u} := by
  intro Ω _ P Y μ h hbd
  have key : ∀ (i : Fin 2) (m : ℕ), ∀ᵐ ω ∂P, ω ∉ {ω | ∃ x ∈ Y ω, ∃ y ∈ Y ω, x ∈ rect (pt (-m) (-m)) (pt m m) ∧
      y ∈ rect (pt (-m) (-m)) (pt m m) ∧ x ≠ y ∧ x i = y i} := by
    intro i m
    obtain ⟨C, hC⟩ := hbd _ (isCompact_rect (pt (-m) (-m)) (pt m m))
    refine measure_eq_zero_iff_ae_notMem.1 (h.measure_tie_eq_zero i m (le_max_right C 0)
      fun A hA hAK => (hC A hA hAK).trans ?_)
    gcongr
    exact le_max_left _ _
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with ω hω
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max |x 0| |x 1|) (max |y 0| |y 1|))
  have hmem : ∀ z : Plane, |z 0| ≤ m → |z 1| ≤ m → z ∈ rect (pt (-m) (-m)) (pt m m) := by
    intro z h0 h1
    simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq]
    exact ⟨(abs_le.1 h0).1, (abs_le.1 h0).2, (abs_le.1 h1).1, (abs_le.1 h1).2⟩
  have hxK := hmem x ((le_max_left _ _).trans ((le_max_left _ _).trans hm))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hm))
  have hyK := hmem y ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  rcases hxy with h0 | h1
  · exact hω 0 m ⟨x, hx, y, hy, hxK, hyK, hne, h0⟩
  · exact hω 1 m ⟨x, hx, y, hy, hxK, hyK, hne, h1⟩

/-- **Proposition 3.1** (`Prop31LongestChainStmt`, arbitrary coupling) from the literature input [Cal16, Theorem 3],
Poisson existence and the two comparisons of laws (the no-ties step is proved: `prop31NoTiesStep_holds`). -/
theorem prop31_of_input_existence_comparison (hI : LongestChainBoxInput) (hE : Prop31PoissonExistenceStep)
    (hCu : Prop31UpperComparisonStep.{u}) (hCl : Prop31LowerComparisonStep.{u}) :
    Prop31LongestChainStmt.{u} :=
  prop31_of_input_steps hI hE hCu hCl prop31NoTiesStep_holds

/-! ## Comparison of laws: the longest chain through cell counts

The law of `ℓ(Y ∩ S)` for a Poisson process `Y` is computed from the counts of `Y` in the cells of finer and finer
grids of the box `R ⊇ S`: on a finite configuration `F ⊆ R`, `ℓ(F)` is, for all fine enough grids, the largest total
count of a chain of cells (`cellChainMax`); the counts of disjoint cells are independent Poisson variables
(`IsPoissonPointProcess.map_counts`), and the probability of an up-set of count vectors increases with the means
(`poissonCountLaw_mono`, by `Po(ρ + δ) = Po(ρ) ∗ Po(δ)`). This gives the two comparison steps
(Kingman's superposition and colouring theorems are not needed). -/

section CellCounts

instance : MeasurableAdd₂ ℕ∞ := ⟨measurable_of_countable _⟩

/-- Auxiliary (not a paper object): the largest total count `∑_{c ∈ Γ} n_c` of a chain `Γ` of cells for the relation
`r`. -/
noncomputable def cellChainMax {K : ℕ} (r : Fin K → Fin K → Prop) (n : Fin K → ℕ∞) : ℕ∞ :=
  ⨆ (Γ : Finset (Fin K)) (_ : IsChain r (Γ : Set (Fin K))), ∑ c ∈ Γ, n c

lemma cellChainMax_mono {K : ℕ} (r : Fin K → Fin K → Prop) {n n' : Fin K → ℕ∞} (h : n ≤ n') :
    cellChainMax r n ≤ cellChainMax r n' :=
  iSup₂_mono fun _ _ => Finset.sum_le_sum fun c _ => h c

/-- Auxiliary: the law `⊗_c Po(ρ_c)` of independent `ℕ∞`-valued Poisson counts with means `ρ_c`. -/
noncomputable def poissonCountLaw {K : ℕ} (ρ : Fin K → ℝ≥0) : Measure (Fin K → ℕ∞) :=
  Measure.pi fun c => Po(ℕ∞, ρ c)

instance {K : ℕ} (ρ : Fin K → ℝ≥0) : IsProbabilityMeasure (poissonCountLaw ρ) := by
  unfold poissonCountLaw
  infer_instance

/-- Superposition of independent Poisson count vectors: `⊗ Po(ρ + δ)` is the law of the sum of independent vectors
with laws `⊗ Po(ρ)`, `⊗ Po(δ)`. -/
lemma poissonCountLaw_add {K : ℕ} (ρ δ : Fin K → ℝ≥0) :
    poissonCountLaw (ρ + δ) =
      ((poissonCountLaw ρ).prod (poissonCountLaw δ)).map (fun p => p.1 + p.2) := by
  have h1 : poissonCountLaw (ρ + δ) =
      Measure.pi fun c => ((Po(ℕ∞, ρ c)).prod (Po(ℕ∞, δ c))).map (fun x => x.1 + x.2) := by
    unfold poissonCountLaw
    congr 1
    funext c
    rw [Pi.add_apply, ← map_cast_poissonMeasure_conv]
    rfl
  rw [h1]
  unfold poissonCountLaw
  rw [← Measure.pi_map_pi (fun c => (measurable_of_countable _).aemeasurable),
    ← (measurePreserving_arrowProdEquivProdArrow ℕ∞ ℕ∞ (Fin K) _ _).map_eq,
    Measure.map_map (measurable_of_countable _) (MeasurableEquiv.measurable _)]
  rfl

/-- **Monotonicity in the means**: the probability of an up-set of count vectors increases with the means. -/
lemma poissonCountLaw_mono {K : ℕ} {ρ ρ' : Fin K → ℝ≥0} (h : ρ ≤ ρ') {U : Set (Fin K → ℕ∞)}
    (hU : ∀ n n', n ≤ n' → n ∈ U → n' ∈ U) : poissonCountLaw ρ U ≤ poissonCountLaw ρ' U := by
  obtain ⟨δ, rfl⟩ : ∃ δ, ρ' = ρ + δ := ⟨ρ' - ρ, by funext c; simp [add_tsub_cancel_of_le (h c)]⟩
  rw [poissonCountLaw_add, Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  calc poissonCountLaw ρ U = (poissonCountLaw ρ).prod (poissonCountLaw δ) (U ×ˢ Set.univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ _ := measure_mono fun p hp => hU _ _ (fun c => le_self_add) hp.1

/-- The **joint law of the counts** of a Poisson process in finitely many disjoint cells of finite mean measure is the
product of the Poisson laws. -/
lemma IsPoissonPointProcess.map_counts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Set Plane}
    {μ : Measure Plane} (h : IsPoissonPointProcess P Y μ) {K : ℕ} (B : Fin K → Set Plane)
    (hB : ∀ c, MeasurableSet (B c)) (hμ : ∀ c, μ (B c) < ⊤) (hd : Pairwise (Function.onFun Disjoint B)) :
    P.map (fun ω c => (Y ω ∩ B c).encard) = poissonCountLaw (fun c => (μ (B c)).toNNReal) := by
  haveI := h.isProbabilityMeasure
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun c => (h.measurable_encard_inter _ (hB c) (hμ c)).aemeasurable).1
    (h.iIndepFun_encard_inter K B hB hμ hd)]
  unfold poissonCountLaw
  congr 1
  funext c
  exact (h.hasLaw_encard_inter _ (hB c) (hμ c)).map_eq

end CellCounts

section Grid

/-- Auxiliary: the index `min(⌊2^m (z_i - a_i)/(b_i - a_i)⌋₊, 2^m - 1)` of the column (`i = 0`) or row (`i = 1`) of
the `2^m × 2^m` grid of `[a, b]` containing `z`. -/
noncomputable def gridIdx (a b : Plane) (m : ℕ) (i : Fin 2) (z : Plane) : ℕ :=
  min ⌊(2 : ℝ) ^ m * ((z i - a i) / (b i - a i))⌋₊ (2 ^ m - 1)

lemma gridIdx_lt (a b : Plane) (m : ℕ) (i : Fin 2) (z : Plane) : gridIdx a b m i z < 2 ^ m :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos m) one_pos)

/-- Auxiliary: the cell of the `2^m × 2^m` grid of `[a, b]` containing `z`, as an element of `Fin (2^m * 2^m)`. -/
noncomputable def gridCell (a b : Plane) (m : ℕ) (z : Plane) : Fin (2 ^ m * 2 ^ m) :=
  finProdFinEquiv (⟨gridIdx a b m 0 z, gridIdx_lt a b m 0 z⟩, ⟨gridIdx a b m 1 z, gridIdx_lt a b m 1 z⟩)

/-- Auxiliary: the coordinatewise order of the cells of the `2^m × 2^m` grid. -/
def cellLE (m : ℕ) (c c' : Fin (2 ^ m * 2 ^ m)) : Prop :=
  finProdFinEquiv.symm c ≤ finProdFinEquiv.symm c'

/-- Auxiliary: the cell `c` of the `2^m × 2^m` grid of `[a, b]`. -/
def gridCellSet (a b : Plane) (m : ℕ) (c : Fin (2 ^ m * 2 ^ m)) : Set Plane :=
  rect a b ∩ {z | gridCell a b m z = c}

lemma cellLE_gridCell_iff (a b : Plane) (m : ℕ) (x y : Plane) :
    cellLE m (gridCell a b m x) (gridCell a b m y) ↔
      gridIdx a b m 0 x ≤ gridIdx a b m 0 y ∧ gridIdx a b m 1 x ≤ gridIdx a b m 1 y := by
  simp [cellLE, gridCell, Prod.mk_le_mk, Fin.le_def]

lemma gridIdx_mono {a b : Plane} (m : ℕ) {i : Fin 2} (hab : a i < b i) {x y : Plane} (h : x i ≤ y i) :
    gridIdx a b m i x ≤ gridIdx a b m i y := by
  unfold gridIdx
  gcongr

/-- Separation by fine grids: if `y_i < x_i` for two points of `[a, b]`, then for all large `m` the `i`-th grid index
of `y` is smaller than that of `x`. -/
lemma eventually_gridIdx_lt {a b : Plane} {i : Fin 2} (hab : a i < b i) {x y : Plane} (hx : x i ≤ b i)
    (hy : a i ≤ y i) (hyx : y i < x i) : ∀ᶠ m in atTop, gridIdx a b m i y < gridIdx a b m i x := by
  have hL : 0 < b i - a i := sub_pos.2 hab
  set s := (x i - a i) / (b i - a i) with hs
  set t := (y i - a i) / (b i - a i) with ht
  have hts : t < s := div_lt_div_of_pos_right (by linarith) hL
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hL.le
  have hs1 : s ≤ 1 := (div_le_one hL).2 (by linarith)
  have hev : ∀ᶠ m : ℕ in atTop, 1 / (s - t) < (2 : ℝ) ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop _
  filter_upwards [hev] with m hm
  have hpos : 0 < s - t := sub_pos.2 hts
  have h1 : 1 < (2 : ℝ) ^ m * (s - t) := by
    rw [div_lt_iff₀ hpos] at hm
    linarith
  have hfl : (⌊(2 : ℝ) ^ m * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ m * t := Nat.floor_le (by positivity)
  have hM : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_two, Nat.cast_one]
  have hlt1 : ⌊(2 : ℝ) ^ m * t⌋₊ < 2 ^ m - 1 := by
    have : (⌊(2 : ℝ) ^ m * t⌋₊ : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
      rw [hM]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
    exact_mod_cast this
  have hlt2 : ⌊(2 : ℝ) ^ m * t⌋₊ < ⌊(2 : ℝ) ^ m * s⌋₊ := by
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_floor ?_)
    push_cast
    linarith
  unfold gridIdx
  rw [← hs, ← ht, min_eq_left hlt1.le]
  exact lt_min hlt2 hlt1

/-- **Coarse comparability implies comparability on fine grids**: for a finite configuration `F ⊆ [a, b]`, for all
large `m`, two points of `F` whose cells are comparable are comparable. -/
lemma eventually_compLE_of_cellLE {a b : Plane} (h0 : a 0 < b 0) (h1 : a 1 < b 1) (F : Finset Plane)
    (hF : (F : Set Plane) ⊆ rect a b) :
    ∀ᶠ m in atTop, ∀ x ∈ F, ∀ y ∈ F, cellLE m (gridCell a b m x) (gridCell a b m y) → CompLE x y := by
  rw [eventually_all_finset]
  intro x hx
  rw [eventually_all_finset]
  intro y hy
  by_cases hxy : CompLE x y
  · exact Eventually.of_forall fun _ _ => hxy
  have hxR := hF hx
  have hyR := hF hy
  simp only [rect, Set.mem_setOf_eq] at hxR hyR
  rcases not_and_or.1 hxy with h | h
  · filter_upwards [eventually_gridIdx_lt (i := 0) h0 hxR.2.1 hyR.1 (not_le.1 h)] with m hm hc
    exact absurd ((cellLE_gridCell_iff a b m x y).1 hc).1 (not_le.2 hm)
  · filter_upwards [eventually_gridIdx_lt (i := 1) h1 hxR.2.2.2 hyR.2.2.1 (not_le.1 h)] with m hm hc
    exact absurd ((cellLE_gridCell_iff a b m x y).1 hc).2 (not_le.2 hm)

lemma encard_inter_gridCellSet (a b : Plane) (m : ℕ) (F : Finset Plane) (hF : (F : Set Plane) ⊆ rect a b)
    (c : Fin (2 ^ m * 2 ^ m)) :
    ((F : Set Plane) ∩ gridCellSet a b m c).encard = ((F.filter fun z => gridCell a b m z = c).card : ℕ∞) := by
  classical
  rw [← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext z
  simp only [gridCellSet, Set.mem_inter_iff, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hF h.1, h.2⟩⟩

/-- **The longest chain through cell counts**: for a finite configuration `F ⊆ [a, b]` and all large `m`,
`ℓ(F)` equals the largest total count of a chain of cells of the `2^m × 2^m` grid. -/
lemma eventually_longestChain_eq_cellChainMax {a b : Plane} (h0 : a 0 < b 0) (h1 : a 1 < b 1) (F : Finset Plane)
    (hF : (F : Set Plane) ⊆ rect a b) :
    ∀ᶠ m in atTop, longestChain (F : Set Plane) =
      cellChainMax (cellLE m) (fun c => ((F : Set Plane) ∩ gridCellSet a b m c).encard) := by
  classical
  filter_upwards [eventually_compLE_of_cellLE h0 h1 F hF] with m hm
  simp_rw [encard_inter_gridCellSet a b m F hF]
  -- the fibre identity `∑_{c ∈ Γ} #(F ∩ c) = #(F ∩ ⋃_{c ∈ Γ} c)`
  have hfib : ∀ Γ : Finset (Fin (2 ^ m * 2 ^ m)),
      ∑ c ∈ Γ, (((F.filter fun z => gridCell a b m z = c).card : ℕ) : ℕ∞) =
        ((F.filter fun z => gridCell a b m z ∈ Γ).card : ℕ∞) := by
    intro Γ
    rw [Finset.card_eq_sum_card_fiberwise (s := F.filter fun z => gridCell a b m z ∈ Γ) (f := gridCell a b m)
      (t := Γ) (fun z hz => (Finset.mem_filter.1 hz).2)]
    push_cast
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.filter_filter, Finset.filter_congr (s := F) (p := fun z => gridCell a b m z ∈ Γ ∧ gridCell a b m z = c)
      (q := fun z => gridCell a b m z = c) (fun z _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hc, h⟩⟩)]
  apply le_antisymm
  · -- `ℓ(F) ≤ max`: the cells of a chain form a chain of cells
    unfold longestChain
    refine iSup₂_le fun C hC => iSup_le fun hch => ?_
    have hCfin : C.Finite := (F.finite_toSet).subset hC
    set Cs := hCfin.toFinset
    have hΓ : IsChain (cellLE m) ((Cs.image (gridCell a b m) : Finset _) : Set (Fin (2 ^ m * 2 ^ m))) := by
      intro c hc c' hc' hne
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hc hc'
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨y, hy, rfl⟩ := hc'
      replace hx := hCfin.mem_toFinset.1 hx
      replace hy := hCfin.mem_toFinset.1 hy
      have hxy : x ≠ y := fun h => hne (by rw [h])
      have hxR := hF (hC hx)
      have hyR := hF (hC hy)
      simp only [rect, Set.mem_setOf_eq] at hxR hyR
      rcases hch hx hy hxy with h | h
      · exact Or.inl ((cellLE_gridCell_iff a b m x y).2
          ⟨gridIdx_mono m (by linarith) h.1, gridIdx_mono m (by linarith) h.2⟩)
      · exact Or.inr ((cellLE_gridCell_iff a b m y x).2
          ⟨gridIdx_mono m (by linarith) h.1, gridIdx_mono m (by linarith) h.2⟩)
    refine le_trans ?_ (le_iSup₂_of_le (Cs.image (gridCell a b m)) hΓ le_rfl)
    rw [hfib, ← hCfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_le_card fun z hz => Finset.mem_filter.2
      ⟨by simpa using hC (hCfin.mem_toFinset.1 hz), Finset.mem_image_of_mem _ hz⟩
  · -- `max ≤ ℓ(F)` for fine grids: the points of a chain of cells form a chain
    refine iSup₂_le fun Γ hΓ => ?_
    rw [hfib]
    set G := F.filter fun z => gridCell a b m z ∈ Γ
    have hG : IsChain CompLE (G : Set Plane) := by
      intro x hx y hy hxy
      simp only [G, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
      by_cases hc : gridCell a b m x = gridCell a b m y
      · have hle : cellLE m (gridCell a b m x) (gridCell a b m y) := by
          rw [hc]
          exact le_rfl
        exact Or.inl (hm x hx.1 y hy.1 hle)
      · rcases hΓ hx.2 hy.2 hc with h | h
        · exact Or.inl (hm x hx.1 y hy.1 h)
        · exact Or.inr (hm y hy.1 x hx.1 h)
    rw [← Set.encard_coe_eq_coe_finsetCard]
    unfold longestChain
    exact le_iSup₂_of_le (G : Set Plane) (Finset.coe_subset.2 (Finset.filter_subset _ _)) (le_iSup_of_le hG le_rfl)

end Grid

section LawLimit

lemma measurable_gridIdx (a b : Plane) (m : ℕ) (i : Fin 2) : Measurable (gridIdx a b m i) :=
  (measurable_from_nat (f := fun k => min k (2 ^ m - 1))).comp (Nat.measurable_floor.comp (by fun_prop))

lemma gridCell_eq_iff (a b : Plane) (m : ℕ) (z : Plane) (c : Fin (2 ^ m * 2 ^ m)) :
    gridCell a b m z = c ↔
      gridIdx a b m 0 z = (finProdFinEquiv.symm c).1.val ∧ gridIdx a b m 1 z = (finProdFinEquiv.symm c).2.val := by
  rw [gridCell, Equiv.apply_eq_iff_eq_symm_apply, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]

lemma measurableSet_gridCellSet (a b : Plane) (m : ℕ) (c : Fin (2 ^ m * 2 ^ m)) :
    MeasurableSet (gridCellSet a b m c) := by
  have : {z | gridCell a b m z = c} = gridIdx a b m 0 ⁻¹' {(finProdFinEquiv.symm c).1.val} ∩
      gridIdx a b m 1 ⁻¹' {(finProdFinEquiv.symm c).2.val} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, gridCell_eq_iff]
  unfold gridCellSet
  rw [this]
  exact (isClosed_rect a b).measurableSet.inter ((measurable_gridIdx a b m 0 (measurableSet_singleton _)).inter
    (measurable_gridIdx a b m 1 (measurableSet_singleton _)))

lemma pairwise_disjoint_inter_gridCellSet (a b : Plane) (m : ℕ) (S : Set Plane) :
    Pairwise (Function.onFun Disjoint fun c => S ∩ gridCellSet a b m c) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ h1 h2 => hne (h1.2.2.symm.trans h2.2.2)

/-- **The law of the longest chain as a limit of cell-count laws**: for a Poisson process `Y` with `μ(S) < ∞`,
`S ⊆ [a, b]`, and any property `p` of the length, `P(p(ℓ(Y ∩ S)))` is the limit of the probabilities, under
independent Poisson counts with means `μ(S ∩ cell)`, that the largest count of a chain of cells has property `p`. -/
lemma IsPoissonPointProcess.tendsto_cellChainMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Set Plane} {μ : Measure Plane} (h : IsPoissonPointProcess P Y μ) {a b : Plane} (h0 : a 0 < b 0)
    (h1 : a 1 < b 1) {S : Set Plane} (hS : MeasurableSet S) (hSR : S ⊆ rect a b) (hμS : μ S < ⊤)
    (p : ℕ∞ → Prop) :
    Tendsto (fun m => poissonCountLaw (fun c => (μ (S ∩ gridCellSet a b m c)).toNNReal)
        {n | p (cellChainMax (cellLE m) n)}) atTop (𝓝 (P {ω | p (longestChain (Y ω ∩ S))})) := by
  haveI := h.isProbabilityMeasure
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
  have hPA : ∀ m, P (A m) = poissonCountLaw (fun c => (μ (S ∩ gridCellSet a b m c)).toNNReal)
      {n | p (cellChainMax (cellLE m) n)} := fun m => by
    rw [← h.map_counts _ (hB m) (hμB m) (pairwise_disjoint_inter_gridCellSet a b m S),
      Measure.map_apply (hNm m) (Set.to_countable _).measurableSet]
    rfl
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
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, (ω ∈ A m ↔ ω ∈ A') := by
    filter_upwards [hev, hiff] with ω hω hω'
    exact hω.mono fun m hm => hm.trans hω'.symm
  have hcongr : P A' = P {ω | p (longestChain (Y ω ∩ S))} := by
    refine measure_congr ?_
    filter_upwards [hiff] with ω hω
    exact propext hω
  rw [← hcongr]
  exact (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA' hAm hlim).congr hPA

end LawLimit

section CellVolume

lemma rect_inter_gridCellSet (a b : Plane) (m : ℕ) (c : Fin (2 ^ m * 2 ^ m)) :
    rect a b ∩ gridCellSet a b m c = gridCellSet a b m c :=
  Set.inter_eq_right.2 Set.inter_subset_left

lemma gridIdx_bounds {a b : Plane} (m : ℕ) {i : Fin 2} (hab : a i < b i) {z : Plane} (hz0 : a i ≤ z i)
    (hz1 : z i ≤ b i) :
    a i + gridIdx a b m i z * ((b i - a i) / 2 ^ m) ≤ z i ∧
      z i ≤ a i + (gridIdx a b m i z + 1) * ((b i - a i) / 2 ^ m) := by
  have hL : 0 < b i - a i := sub_pos.2 hab
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hh : 0 ≤ (b i - a i) / 2 ^ m := (div_pos hL h2).le
  set t := (2 : ℝ) ^ m * ((z i - a i) / (b i - a i)) with ht
  have ht0 : 0 ≤ t := mul_nonneg h2.le (div_nonneg (by linarith) hL.le)
  have htM : t ≤ 2 ^ m := by
    have : (z i - a i) / (b i - a i) ≤ 1 := (div_le_one hL).2 (by linarith)
    nlinarith
  have hth : t * ((b i - a i) / 2 ^ m) = z i - a i := by
    rw [ht]
    field_simp
  have hp1 : (gridIdx a b m i z : ℝ) ≤ t := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht0)
  have hp2 : t ≤ gridIdx a b m i z + 1 := by
    unfold gridIdx
    rw [← ht]
    rcases min_choice ⌊t⌋₊ (2 ^ m - 1) with h | h
    · rw [h]
      exact (Nat.lt_floor_add_one t).le
    · rw [h, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      linarith
  have e1 := mul_le_mul_of_nonneg_right hp1 hh
  have e2 := mul_le_mul_of_nonneg_right hp2 hh
  constructor <;> linarith

lemma gridIdx_eq_of_mem_Ioo {a b : Plane} (m : ℕ) {i : Fin 2} (hab : a i < b i) {z : Plane} {p : ℕ}
    (hp : p < 2 ^ m) (h1 : a i + p * ((b i - a i) / 2 ^ m) < z i)
    (h2 : z i < a i + (p + 1) * ((b i - a i) / 2 ^ m)) : gridIdx a b m i z = p := by
  have hL : 0 < b i - a i := sub_pos.2 hab
  have hh : 0 < (b i - a i) / 2 ^ m := div_pos hL (by positivity)
  set t := (2 : ℝ) ^ m * ((z i - a i) / (b i - a i)) with ht
  have hth : t * ((b i - a i) / 2 ^ m) = z i - a i := by
    rw [ht]
    field_simp
  have hpt : (p : ℝ) < t := lt_of_mul_lt_mul_right (by rw [hth]; linarith) hh.le
  have htp : t < p + 1 := lt_of_mul_lt_mul_right (by rw [hth]; linarith) hh.le
  have hfl : ⌊t⌋₊ = p := (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])).2 ⟨hpt.le, htp⟩
  unfold gridIdx
  rw [← ht, hfl]
  exact min_eq_left (Nat.le_sub_one_of_lt hp)

/-- The cells of the `2^m × 2^m` grid of `[a, b]` have area `|[a, b]| / 4^m`. -/
lemma volume_gridCellSet {a b : Plane} (h0 : a 0 < b 0) (h1 : a 1 < b 1) (m : ℕ) (c : Fin (2 ^ m * 2 ^ m)) :
    volume (gridCellSet a b m c) = ENNReal.ofReal ((b 0 - a 0) / 2 ^ m * ((b 1 - a 1) / 2 ^ m)) := by
  set p : ℕ := (finProdFinEquiv.symm c).1.val with hp
  set q : ℕ := (finProdFinEquiv.symm c).2.val with hq
  have hpl : p < 2 ^ m := (finProdFinEquiv.symm c).1.isLt
  have hql : q < 2 ^ m := (finProdFinEquiv.symm c).2.isLt
  set k0 := (b 0 - a 0) / 2 ^ m with hk0
  set k1 := (b 1 - a 1) / 2 ^ m with hk1
  have hk0p : 0 < k0 := div_pos (sub_pos.2 h0) (by positivity)
  have hk1p : 0 < k1 := div_pos (sub_pos.2 h1) (by positivity)
  have hpm : (p : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hpl
  have hqm : (q : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hql
  have e0 : (2 : ℝ) ^ m * k0 = b 0 - a 0 := by rw [hk0]; field_simp
  have e1 : (2 : ℝ) ^ m * k1 = b 1 - a 1 := by rw [hk1]; field_simp
  have hinner : {z : Plane | z 0 ∈ Set.Ioo (a 0 + p * k0) (a 0 + (p + 1) * k0) ∧
      z 1 ∈ Set.Ioo (a 1 + q * k1) (a 1 + (q + 1) * k1)} ⊆ gridCellSet a b m c := by
    rintro z ⟨hz0, hz1⟩
    refine ⟨?_, (gridCell_eq_iff a b m z c).2
      ⟨gridIdx_eq_of_mem_Ioo m h0 hpl hz0.1 hz0.2, gridIdx_eq_of_mem_Ioo m h1 hql hz1.1 hz1.2⟩⟩
    have f0 := mul_le_mul_of_nonneg_right hpm hk0p.le
    have f1 := mul_le_mul_of_nonneg_right hqm hk1p.le
    have g0 := mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) hk0p.le
    have g1 := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) hk1p.le
    simp only [rect, Set.mem_setOf_eq]
    refine ⟨by linarith [hz0.1], by linarith [hz0.2], by linarith [hz1.1], by linarith [hz1.2]⟩
  have houter : gridCellSet a b m c ⊆ {z : Plane | z 0 ∈ Set.Icc (a 0 + p * k0) (a 0 + (p + 1) * k0) ∧
      z 1 ∈ Set.Icc (a 1 + q * k1) (a 1 + (q + 1) * k1)} := by
    rintro z ⟨hzR, hzc⟩
    obtain ⟨i0, i1⟩ := (gridCell_eq_iff a b m z c).1 hzc
    simp only [rect, Set.mem_setOf_eq] at hzR
    have b0 := gridIdx_bounds m h0 hzR.1 hzR.2.1
    have b1 := gridIdx_bounds m h1 hzR.2.2.1 hzR.2.2.2
    rw [i0] at b0
    rw [i1] at b1
    exact ⟨⟨b0.1, b0.2⟩, ⟨b1.1, b1.2⟩⟩
  have hvi : volume {z : Plane | z 0 ∈ Set.Ioo (a 0 + p * k0) (a 0 + (p + 1) * k0) ∧
      z 1 ∈ Set.Ioo (a 1 + q * k1) (a 1 + (q + 1) * k1)} = ENNReal.ofReal (k0 * k1) := by
    rw [volume_coordBox measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hvo : volume {z : Plane | z 0 ∈ Set.Icc (a 0 + p * k0) (a 0 + (p + 1) * k0) ∧
      z 1 ∈ Set.Icc (a 1 + q * k1) (a 1 + (q + 1) * k1)} = ENNReal.ofReal (k0 * k1) := by
    rw [volume_coordBox measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  exact le_antisymm ((measure_mono houter).trans hvo.le) (hvi.symm.le.trans (measure_mono hinner))

end CellVolume

/-! ## The comparison steps -/

lemma poissonIntensity_const_apply (t : ℝ) (A : Set Plane) :
    poissonIntensity Set.univ (fun _ => t) A = ENNReal.ofReal t * volume A := by
  simp only [poissonIntensity, Measure.restrict_univ, withDensity_const, Measure.smul_apply, smul_eq_mul]

/-- The mean measure `c |R| · Lebesgue` of a cell of the grid of `[0,1]²` equals `c` times the area of the
corresponding cell of the grid of `R = [a, b]` (the mapping theorem, at the level of cells). -/
lemma ofReal_mul_volume_gridCellSet {a b : Plane} (h0 : a 0 < b 0) (h1 : a 1 < b 1) {c : ℝ} (hc : 0 ≤ c) (m : ℕ)
    (c' : Fin (2 ^ m * 2 ^ m)) :
    ENNReal.ofReal c * volume (gridCellSet a b m c') =
      poissonIntensity Set.univ (fun _ => c * ((b 0 - a 0) * (b 1 - a 1)))
        (rect 0 (pt 1 1) ∩ gridCellSet 0 (pt 1 1) m c') := by
  have hU0 : (0 : Plane) 0 < (pt 1 1) 0 := by simp
  have hU1 : (0 : Plane) 1 < (pt 1 1) 1 := by simp
  rw [rect_inter_gridCellSet, poissonIntensity_const_apply, volume_gridCellSet h0 h1,
    volume_gridCellSet hU0 hU1, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (mul_nonneg hc (mul_nonneg (sub_pos.2 h0).le (sub_pos.2 h1).le))]
  congr 1
  simp only [pt_zero, pt_one, PiLp.zero_apply, sub_zero]
  field_simp

/-- The probability of a down-set of count vectors decreases with the means. -/
lemma poissonCountLaw_anti {K : ℕ} {ρ ρ' : Fin K → ℝ≥0} (h : ρ ≤ ρ') {D : Set (Fin K → ℕ∞)}
    (hD : ∀ n n', n ≤ n' → n' ∈ D → n ∈ D) : poissonCountLaw ρ' D ≤ poissonCountLaw ρ D := by
  have hU := poissonCountLaw_mono h (U := Dᶜ) fun n n' hnn' hn hn' => hn (hD n n' hnn' hn')
  rw [prob_compl_eq_one_sub (Set.to_countable _).measurableSet,
    prob_compl_eq_one_sub (Set.to_countable _).measurableSet] at hU
  exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).1 hU

/-- **`Prop31UpperComparisonStep` holds** (cell counts, `poissonCountLaw_mono`, and the limit
`IsPoissonPointProcess.tendsto_cellChainMax` for both processes). -/
theorem prop31UpperComparisonStep_holds : Prop31UpperComparisonStep.{u} := by
  intro Ω _ P Y μ hY Ω' _ P' Z a b c h0 h1 hc hZ S hS hSR hμS k
  have hU0 : (0 : Plane) 0 < (pt 1 1) 0 := by simp
  have hU1 : (0 : Plane) 1 < (pt 1 1) 1 := by simp
  set ν := poissonIntensity Set.univ (fun _ => c * ((b 0 - a 0) * (b 1 - a 1))) with hνdef
  have hUfin : ν (rect 0 (pt 1 1)) < ⊤ := by
    rw [hνdef, poissonIntensity_const_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_rect _ _).measure_lt_top
  have hμSfin : μ S < ⊤ := by
    have h' := hμS Set.univ MeasurableSet.univ
    rw [Set.univ_inter] at h'
    exact h'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono hSR).trans_lt (isCompact_rect a b).measure_lt_top))
  have L1 := hY.tendsto_cellChainMax h0 h1 hS hSR hμSfin (fun L => (k : ℕ∞) ≤ L)
  have L2 := hZ.tendsto_cellChainMax hU0 hU1 (isClosed_rect _ _).measurableSet subset_rfl hUfin
    (fun L => (k : ℕ∞) ≤ L)
  refine le_of_tendsto_of_tendsto' L1 L2 fun m => poissonCountLaw_mono (fun c' => ?_)
    fun n n' hnn' hn => le_trans hn (cellChainMax_mono _ hnn')
  refine ENNReal.toNNReal_mono (ne_top_of_le_ne_top hUfin.ne (measure_mono Set.inter_subset_left)) ?_
  calc μ (S ∩ gridCellSet a b m c') = μ (gridCellSet a b m c' ∩ S) := by rw [Set.inter_comm]
    _ ≤ ENNReal.ofReal c * volume (gridCellSet a b m c' ∩ S) := hμS _ (measurableSet_gridCellSet a b m c')
    _ ≤ ENNReal.ofReal c * volume (gridCellSet a b m c') := by gcongr; exact Set.inter_subset_left
    _ = ν (rect 0 (pt 1 1) ∩ gridCellSet 0 (pt 1 1) m c') := ofReal_mul_volume_gridCellSet h0 h1 hc.le m c'

/-- **`Prop31LowerComparisonStep` holds** (cell counts, `poissonCountLaw_anti`, and the limit
`IsPoissonPointProcess.tendsto_cellChainMax` for both processes). -/
theorem prop31LowerComparisonStep_holds : Prop31LowerComparisonStep.{u} := by
  intro Ω _ P Y μ hY Ω' _ P' Z a b c h0 h1 hc hZ hμR hμA k
  have hU0 : (0 : Plane) 0 < (pt 1 1) 0 := by simp
  have hU1 : (0 : Plane) 1 < (pt 1 1) 1 := by simp
  set ν := poissonIntensity Set.univ (fun _ => c * ((b 0 - a 0) * (b 1 - a 1))) with hνdef
  have hUfin : ν (rect 0 (pt 1 1)) < ⊤ := by
    rw [hνdef, poissonIntensity_const_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_rect _ _).measure_lt_top
  have L1 := hY.tendsto_cellChainMax h0 h1 (isClosed_rect a b).measurableSet subset_rfl hμR
    (fun L => L ≤ (k : ℕ∞))
  have L2 := hZ.tendsto_cellChainMax hU0 hU1 (isClosed_rect _ _).measurableSet subset_rfl hUfin
    (fun L => L ≤ (k : ℕ∞))
  refine le_of_tendsto_of_tendsto' L1 L2 fun m => poissonCountLaw_anti (fun c' => ?_)
    fun n n' hnn' hn' => le_trans (cellChainMax_mono _ hnn') hn'
  refine ENNReal.toNNReal_mono (ne_top_of_le_ne_top hμR.ne (measure_mono Set.inter_subset_left)) ?_
  calc ν (rect 0 (pt 1 1) ∩ gridCellSet 0 (pt 1 1) m c')
      = ENNReal.ofReal c * volume (gridCellSet a b m c') := (ofReal_mul_volume_gridCellSet h0 h1 hc.le m c').symm
    _ ≤ μ (gridCellSet a b m c') := hμA _ (measurableSet_gridCellSet a b m c') Set.inter_subset_left
    _ = μ (rect a b ∩ gridCellSet a b m c') := by rw [rect_inter_gridCellSet]

/-- **Proposition 3.1** (`Prop31LongestChainStmt`, arbitrary coupling) from the literature input [Cal16, Theorem 3]
(`LongestChainBoxInput`) and Poisson existence; the comparison and no-ties steps are proved. -/
theorem prop31_of_input_existence (hI : LongestChainBoxInput) (hE : Prop31PoissonExistenceStep) :
    Prop31LongestChainStmt.{u} :=
  prop31_of_input_existence_comparison hI hE prop31UpperComparisonStep_holds prop31LowerComparisonStep_holds

/-! ## Existence of homogeneous Poisson processes on `ℝ²`: superposition of independent finite processes -/

section Superposition

/-- The number of elements of an increasing union is the supremum of the numbers of elements. -/
lemma encard_iUnion_of_monotone {α : Type*} {S : ℕ → Set α} (hS : Monotone S) :
    (⋃ K, S K).encard = ⨆ K, (S K).encard := by
  refine le_antisymm ?_ (iSup_le fun K => Set.encard_le_encard (Set.subset_iUnion S K))
  -- a finite subset of the union lies in one `S K`
  have hsub : ∀ T : Set α, T.Finite → T ⊆ ⋃ K, S K → ∃ K, T ⊆ S K := by
    intro T hT hTS
    have : ∀ x ∈ hT.toFinset, ∃ K, x ∈ S K := fun x hx => Set.mem_iUnion.1 (hTS (hT.mem_toFinset.1 hx))
    choose! f hf using this
    exact ⟨hT.toFinset.sup f, fun x hx =>
      hS (Finset.le_sup (hT.mem_toFinset.2 hx)) (hf x (hT.mem_toFinset.2 hx))⟩
  by_cases hfin : (⋃ K, S K).Finite
  · obtain ⟨K, hK⟩ := hsub _ hfin subset_rfl
    exact (Set.encard_le_encard hK).trans (le_iSup (fun K => (S K).encard) K)
  · have hnat : ∀ n : ℕ, (n : ℕ∞) ≤ ⨆ K, (S K).encard := by
      intro n
      obtain ⟨T, hTS, hTn⟩ := Set.exists_subset_encard_eq (s := ⋃ K, S K) (k := (n : ℕ∞))
        (by rw [Set.Infinite.encard_eq hfin]; exact le_top)
      have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTn
      obtain ⟨K, hK⟩ := hsub T hTfin hTS
      exact hTn ▸ (Set.encard_le_encard hK).trans (le_iSup (fun K => (S K).encard) K)
    rcases eq_or_ne (⨆ K, (S K).encard) ⊤ with h | h
    · rw [h]
      exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
      have := hnat (m + 1)
      rw [← hm] at this
      norm_cast at this
      omega

lemma poissonCountLaw_singleton_zero {K : ℕ} (δ : Fin K → ℝ≥0) :
    poissonCountLaw δ {0} = ENNReal.ofReal (Real.exp (-(∑ i, (δ i : ℝ)))) := by
  unfold poissonCountLaw
  rw [Measure.pi_singleton]
  have h1 : ∀ i, Po(ℕ∞, δ i) {(0 : Fin K → ℕ∞) i} = ENNReal.ofReal (Real.exp (-(δ i : ℝ))) := by
    intro i
    rw [Measure.map_apply (measurable_from_nat) (measurableSet_singleton _)]
    have : ((↑) : ℕ → ℕ∞) ⁻¹' {(0 : Fin K → ℕ∞) i} = {0} := by
      ext n
      simp
    rw [this, poissonMeasure_singleton]
    simp
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum, Finset.sum_neg_distrib]

/-- **Coupling bound**: `⊗ Po(ρ + δ)` and `⊗ Po(ρ)` differ on any set by at most the probability that the extra
independent vector `⊗ Po(δ)` is nonzero. -/
lemma poissonCountLaw_add_le {K : ℕ} (ρ δ : Fin K → ℝ≥0) (A : Set (Fin K → ℕ∞)) :
    poissonCountLaw (ρ + δ) A ≤ poissonCountLaw ρ A + poissonCountLaw δ {0}ᶜ ∧
      poissonCountLaw ρ A ≤ poissonCountLaw (ρ + δ) A + poissonCountLaw δ {0}ᶜ := by
  set μ := (poissonCountLaw ρ).prod (poissonCountLaw δ) with hμ
  have hadd : poissonCountLaw (ρ + δ) A = μ ((fun p => p.1 + p.2) ⁻¹' A) := by
    rw [poissonCountLaw_add, Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet]
  have hA : poissonCountLaw ρ A = μ (A ×ˢ Set.univ) := by
    rw [hμ, Measure.prod_prod, measure_univ, mul_one]
  have hZ : μ (Set.univ ×ˢ ({0}ᶜ : Set (Fin K → ℕ∞))) = poissonCountLaw δ {0}ᶜ := by
    rw [hμ, Measure.prod_prod, measure_univ, one_mul]
  constructor
  · rw [hadd, hA, ← hZ]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro ⟨n, n'⟩ hp
    by_cases h0 : n' = 0
    · left
      simp only [Set.mem_preimage, h0, add_zero] at hp
      exact ⟨hp, trivial⟩
    · exact Or.inr ⟨trivial, h0⟩
  · rw [hadd, hA, ← hZ]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro ⟨n, n'⟩ ⟨hn, -⟩
    by_cases h0 : n' = 0
    · left
      show n + n' ∈ A
      rw [h0, add_zero]
      exact hn
    · exact Or.inr ⟨trivial, h0⟩

/-- **Continuity of `⊗ Po(ρ)` in the means** (on every set), along means increasing to a limit. -/
lemma tendsto_poissonCountLaw {K : ℕ} {ρ : ℕ → Fin K → ℝ≥0} {ρ' : Fin K → ℝ≥0} (hle : ∀ j, ρ j ≤ ρ')
    (hlim : ∀ i, Tendsto (fun j => ρ j i) atTop (𝓝 (ρ' i))) (A : Set (Fin K → ℕ∞)) :
    Tendsto (fun j => poissonCountLaw (ρ j) A) atTop (𝓝 (poissonCountLaw ρ' A)) := by
  have hδ : Tendsto (fun j => ∑ i, ((ρ' - ρ j) i : ℝ)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun i _ =>
      NNReal.tendsto_coe.2 ((tendsto_const_nhds (x := ρ' i)).sub (hlim i))
    simpa using this
  have he : Tendsto (fun j => poissonCountLaw (ρ' - ρ j) {0}ᶜ) atTop (𝓝 0) := by
    simp_rw [prob_compl_eq_one_sub (measurableSet_singleton _), poissonCountLaw_singleton_zero]
    have h1 : Tendsto (fun j => ENNReal.ofReal (Real.exp (-(∑ i, ((ρ' - ρ j) i : ℝ))))) atTop (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hδ.neg)
      simpa [Function.comp_def] using this
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
  have hsum : ∀ j, ρ j + (ρ' - ρ j) = ρ' := fun j => by
    funext i
    simp [add_tsub_cancel_of_le (hle j i)]
  rw [ENNReal.tendsto_nhds (measure_ne_top _ _)]
  intro ε hε
  filter_upwards [(tendsto_order.1 he).2 ε hε] with j hj
  obtain ⟨h1, h2⟩ := poissonCountLaw_add_le (ρ j) (ρ' - ρ j) A
  rw [hsum j] at h1 h2
  refine ⟨tsub_le_iff_right.2 (h1.trans (by gcongr)), h2.trans (by gcongr)⟩

instance {m : ℕ} : MeasurableAdd₂ (Fin m → ℕ∞) := ⟨measurable_of_countable _⟩

/-- `ℕ∞` (with its discrete σ-algebra) is a Borel space: every subset is a countable union of closed singletons. -/
instance : BorelSpace ℕ∞ where
  measurable_eq := by
    refine le_antisymm (fun s _ => ?_) le_top
    rw [← Set.biUnion_of_singleton s]
    refine MeasurableSet.biUnion (Set.to_countable s) fun x _ => ?_
    have : MeasurableSet[borel ℕ∞] ({x}ᶜ) :=
      MeasurableSpace.measurableSet_generateFrom (show IsOpen ({x}ᶜ : Set ℕ∞) from isClosed_singleton.isOpen_compl)
    simpa using this.compl

lemma poissonCountLaw_conv {K : ℕ} (ρ δ : Fin K → ℝ≥0) :
    poissonCountLaw ρ ∗ poissonCountLaw δ = poissonCountLaw (ρ + δ) := by
  rw [poissonCountLaw_add]
  rfl

/-- **Superposition of independent Poisson count vectors**: partial sums of independent vectors with laws
`⊗ Po(ρ_k)` have law `⊗ Po(∑ ρ_k)`. -/
lemma hasLaw_sum_range_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {V : ℕ → Ω → (Fin m → ℕ∞)} (hV : ∀ k, Measurable (V k)) (hind : iIndepFun V P) {ρ : ℕ → Fin m → ℝ≥0}
    (hlaw : ∀ k, HasLaw (V k) (poissonCountLaw (ρ k)) P) (K : ℕ) :
    HasLaw (∑ k ∈ Finset.range (K + 1), V k) (poissonCountLaw (∑ k ∈ Finset.range (K + 1), ρ k)) P := by
  induction K with
  | zero => simpa using hlaw 0
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => ρ k), ← poissonCountLaw_conv]
    exact IndepFun.hasLaw_add ih (hlaw (K + 1)) (hind.indepFun_finsetSum_of_notMem hV (by simp))

/-- A monotone `ℕ∞`-valued sequence with finite supremum is eventually equal to its supremum. -/
lemma eventually_eq_iSup_of_monotone {u : ℕ → ℕ∞} (hu : Monotone u) (h : ⨆ K, u K ≠ ⊤) :
    ∀ᶠ K in atTop, u K = ⨆ K, u K := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h
  have hex : ∃ K0, u K0 = ⨆ K, u K := by
    by_contra hne
    simp only [not_exists] at hne
    have hlt : ∀ K, u K < (N : ℕ∞) := fun K => lt_of_le_of_ne (hN ▸ le_iSup u K) (hN ▸ hne K)
    cases N with
    | zero => exact absurd (hlt 0) (not_lt.2 bot_le)
    | succ N =>
      have h' : ∀ K, u K ≤ N := fun K => by
        have := hlt K
        push_cast at this
        exact (ENat.lt_add_one_iff (ENat.coe_ne_top N)).1 this
      have : ((N + 1 : ℕ) : ℕ∞) ≤ N := hN ▸ iSup_le h'
      norm_cast at this
      omega
  obtain ⟨K0, hK0⟩ := hex
  filter_upwards [eventually_ge_atTop K0] with K hK
  exact le_antisymm (le_iSup u K) (hK0 ▸ hu hK)

/-- **Countable superposition of independent Poisson count vectors**: if `V_k` are independent with laws `⊗ Po(ρ_k)`
and `∑_k ρ_k < ∞`, then `W = ∑_k V_k` (the supremum of the partial sums) has law `⊗ Po(∑_k ρ_k)`. -/
lemma hasLaw_iSup_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {V : ℕ → Ω → (Fin m → ℕ∞)} (hV : ∀ k, Measurable (V k)) (hind : iIndepFun V P) {ρ : ℕ → Fin m → ℝ≥0}
    (hlaw : ∀ k, HasLaw (V k) (poissonCountLaw (ρ k)) P) (hsum : ∀ i, Summable fun k => ρ k i) :
    HasLaw (fun ω i => ⨆ K, ∑ k ∈ Finset.range (K + 1), V k ω i) (poissonCountLaw fun i => ∑' k, ρ k i) P := by
  set S : ℕ → Ω → (Fin m → ℕ∞) := fun K => ∑ k ∈ Finset.range (K + 1), V k with hSdef
  set W : Ω → (Fin m → ℕ∞) := fun ω i => ⨆ K, ∑ k ∈ Finset.range (K + 1), V k ω i with hWdef
  set ρ' : Fin m → ℝ≥0 := fun i => ∑' k, ρ k i with hρ'
  have hS : ∀ K, HasLaw (S K) (poissonCountLaw (∑ k ∈ Finset.range (K + 1), ρ k)) P :=
    hasLaw_sum_range_succ hV hind hlaw
  have hSm : ∀ K, Measurable (S K) := fun K => by
    have h := Finset.measurable_sum (Finset.range (K + 1)) fun k _ => hV k
    convert h using 1
    funext ω
    simp [hSdef, Finset.sum_apply]
  have hSapply : ∀ K ω i, S K ω i = ∑ k ∈ Finset.range (K + 1), V k ω i := fun K ω i => by
    simp [hSdef, Finset.sum_apply]
  have hmono : ∀ ω i, Monotone fun K => S K ω i := fun ω i K K' hKK' => by
    simp only [hSapply]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have hWS : ∀ ω i, W ω i = ⨆ K, S K ω i := fun ω i => by simp only [hWdef, hSapply]
  have hWm : Measurable W := measurable_pi_lambda _ fun i =>
    Measurable.iSup fun K => Finset.measurable_sum _ fun k _ => (measurable_pi_apply i).comp (hV k)
  set Λ : ℕ → Fin m → ℝ≥0 := fun K => ∑ k ∈ Finset.range (K + 1), ρ k with hΛ
  have hΛle : ∀ K, Λ K ≤ ρ' := fun K i => by
    simp only [hΛ, hρ', Finset.sum_apply]
    exact (hsum i).sum_le_tsum _ fun k _ => zero_le
  have hΛlim : ∀ i, Tendsto (fun K => Λ K i) atTop (𝓝 (ρ' i)) := fun i => by
    have := ((hsum i).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    simpa [hΛ, Finset.sum_apply, Function.comp_def] using this
  -- `W` is a.s. finite
  have hfin : ∀ i, P {ω | W ω i = ⊤} = 0 := by
    intro i
    have hbound : ∀ j : ℕ, P {ω | W ω i = ⊤} ≤ poissonCountLaw ρ' {n | (j : ℕ∞) ≤ n i} := by
      intro j
      have hsub : {ω | W ω i = ⊤} ⊆ ⋃ K, {ω | (j : ℕ∞) ≤ S K ω i} := by
        intro ω hω
        simp only [Set.mem_setOf_eq, hWS] at hω
        obtain ⟨K, hK⟩ := lt_iSup_iff.1 (hω ▸ ENat.coe_lt_top j)
        exact Set.mem_iUnion.2 ⟨K, hK.le⟩
      refine (measure_mono hsub).trans ?_
      have hmonoset : Monotone fun K => {ω | (j : ℕ∞) ≤ S K ω i} := fun K K' hKK' ω hω =>
        le_trans hω (hmono ω i hKK')
      rw [hmonoset.measure_iUnion]
      refine iSup_le fun K => ?_
      rw [(hS K).measure_eq (p := fun n => (j : ℕ∞) ≤ n i) (Set.to_countable _).measurableSet]
      exact poissonCountLaw_mono (hΛle K) fun n n' hnn' hn => le_trans hn (hnn' i)
    have hinter : (⋂ j : ℕ, {n : Fin m → ℕ∞ | (j : ℕ∞) ≤ n i}) = {n | n i = ⊤} := by
      ext n
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · intro h
        by_contra hne
        obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hne
        have := h (N + 1)
        rw [← hN] at this
        norm_cast at this
        omega
      · intro h j
        rw [h]
        exact le_top
    have htop : poissonCountLaw ρ' {n | n i = ⊤} = 0 := by
      unfold poissonCountLaw
      refine Measure.pi_eval_preimage_null _ (s := {⊤}) ?_
      rw [Measure.map_apply measurable_from_nat (measurableSet_singleton _)]
      have : ((↑) : ℕ → ℕ∞) ⁻¹' {⊤} = ∅ := by
        ext n
        simp
      rw [this, measure_empty]
    have htend : Tendsto (fun j : ℕ => poissonCountLaw ρ' {n | (j : ℕ∞) ≤ n i}) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := poissonCountLaw ρ')
        (s := fun j : ℕ => {n : Fin m → ℕ∞ | (j : ℕ∞) ≤ n i})
        (fun j => (Set.to_countable _).measurableSet.nullMeasurableSet)
        (fun j j' hjj' n hn => show (j : ℕ∞) ≤ n i from le_trans (by exact_mod_cast hjj') hn)
        ⟨0, measure_ne_top _ _⟩
      rwa [hinter, htop] at this
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' htend hbound)
  have hae : ∀ᵐ ω ∂P, ∀ᶠ K in atTop, S K ω = W ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ i, W ω i ≠ ⊤ := ae_all_iff.2 fun i => measure_eq_zero_iff_ae_notMem.1 (hfin i)
    filter_upwards [h1] with ω hω
    have : ∀ i, ∀ᶠ K in atTop, S K ω i = W ω i := fun i => by
      rw [hWS]
      exact eventually_eq_iSup_of_monotone (hmono ω i) (by rw [← hWS]; exact hω i)
    filter_upwards [Filter.eventually_all.2 this] with K hK
    funext i
    exact hK i
  refine ⟨hWm.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hWm hA]
  have h1 : Tendsto (fun K => P (S K ⁻¹' A)) atTop (𝓝 (P (W ⁻¹' A))) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (hWm hA) (fun K => hSm K hA)
      (hae.mono fun ω hω => hω.mono fun K hK => by rw [Set.mem_preimage, Set.mem_preimage, hK])
  have h2 : Tendsto (fun K => P (S K ⁻¹' A)) atTop (𝓝 (poissonCountLaw ρ' A)) :=
    (tendsto_poissonCountLaw hΛle hΛlim A).congr fun K => by
      rw [← (hS K).map_eq, Measure.map_apply (hSm K) hA]
  exact tendsto_nhds_unique h1 h2

end Superposition

section HomogeneousExistence

/-- Auxiliary (not a paper object): the annulus `{k ≤ ‖z‖ < k + 1}` of `ℝ²`. -/
def annulus (k : ℕ) : Set Plane := {z | (k : ℝ) ≤ ‖z‖ ∧ ‖z‖ < k + 1}

lemma measurableSet_annulus (k : ℕ) : MeasurableSet (annulus k) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

lemma eq_of_mem_annulus {z : Plane} {k k' : ℕ} (h : z ∈ annulus k) (h' : z ∈ annulus k') : k = k' := by
  have e1 : ⌊‖z‖⌋₊ = k := (Nat.floor_eq_iff (norm_nonneg z)).2 h
  have e2 : ⌊‖z‖⌋₊ = k' := (Nat.floor_eq_iff (norm_nonneg z)).2 h'
  rw [← e1, ← e2]

lemma volume_annulus_lt_top (k : ℕ) : volume (annulus k) < ⊤ :=
  (measure_mono fun z (hz : z ∈ annulus k) =>
    (mem_closedBall_zero_iff.2 hz.2.le : z ∈ Metric.closedBall (0 : Plane) (k + 1))).trans_lt
    measure_closedBall_lt_top

lemma pairwise_disjoint_inter_annulus (S : Set Plane) :
    Pairwise (Function.onFun Disjoint fun k => S ∩ annulus k) := fun _ _ hkk' =>
  Set.disjoint_left.2 fun _ h1 h2 => hkk' (eq_of_mem_annulus h1.2 h2.2)

lemma encard_biUnion_range {α : Type*} {Z : ℕ → Set α} (hZ : Pairwise (Function.onFun Disjoint Z)) (n : ℕ) :
    (⋃ k ∈ Finset.range n, Z k).encard = ∑ k ∈ Finset.range n, (Z k).encard := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.set_biUnion_insert,
      Set.encard_union_eq, add_comm]
    exact Set.disjoint_iUnion₂_right.2 fun k hk => hZ (by simp at hk; omega)

/-- **Existence of a homogeneous Poisson process on `ℝ²`** (Kingman's existence theorem [Kin93, §2.5] for the
σ-finite measure `t · Lebesgue`), from the finite case (`PoissonExistenceInput`, proved as `poissonExistence`):
independent Poisson processes of mean measure `t · Lebesgue` on the annuli `{k ≤ ‖z‖ < k + 1}`, on the product space,
superposed. The count vector of the union on disjoint sets is the countable superposition of the independent count
vectors on the annuli (`hasLaw_iSup_sum`). -/
theorem exists_isPoissonPointProcess_const (hK : PoissonExistenceInput) {t : ℝ} :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Y : Ω → Set Plane),
      IsPoissonPointProcess P Y (poissonIntensity Set.univ fun _ => t) := by
  set μ := poissonIntensity Set.univ fun _ : Plane => t with hμ
  set μk : ℕ → Measure Plane := fun k => poissonIntensity (annulus k) (fun _ => t) with hμkdef
  have hμk : ∀ k A, MeasurableSet A → μk k A = ENNReal.ofReal t * volume (A ∩ annulus k) := by
    intro k A hA
    simp only [hμkdef, poissonIntensity, withDensity_const, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA]
  have hfin : ∀ k, IsFiniteMeasure (μk k) := fun k => ⟨by
    rw [hμk k _ MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_annulus_lt_top k)⟩
  choose Ωk mΩk Pk hPk Xk hXk using fun k => hK (μk k) (hfin k) (poissonIntensity_singleton _ _)
  set Q : Measure (Π k, Ωk k) := Measure.infinitePi Pk with hQ
  set Y : (Π k, Ωk k) → Set Plane := fun ω => ⋃ k, (Xk k (ω k) ∩ annulus k) with hY
  have key : ∀ (m : ℕ) (B : Fin m → Set Plane), (∀ i, MeasurableSet (B i)) → (∀ i, μ (B i) < ⊤) →
      Pairwise (Function.onFun Disjoint B) →
      (∀ i, Measurable fun ω => (Y ω ∩ B i).encard) ∧
        HasLaw (fun ω i => (Y ω ∩ B i).encard) (poissonCountLaw fun i => (μ (B i)).toNNReal) Q := by
    intro m B hB hμB hd
    set V : ℕ → (Π k, Ωk k) → (Fin m → ℕ∞) := fun k ω i => (Xk k (ω k) ∩ (B i ∩ annulus k)).encard
      with hVdef
    have hcount : ∀ ω i, (Y ω ∩ B i).encard = ⨆ K, ∑ k ∈ Finset.range (K + 1), V k ω i := by
      intro ω i
      have hU : Y ω ∩ B i = ⋃ K, ⋃ k ∈ Finset.range (K + 1), (Xk k (ω k) ∩ (B i ∩ annulus k)) := by
        ext z
        simp only [hY, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨⟨k, hz, hzA⟩, hzB⟩
          exact ⟨k, k, by omega, hz, hzB, hzA⟩
        · rintro ⟨K, k, -, hz, hzB, hzA⟩
          exact ⟨⟨k, hz, hzA⟩, hzB⟩
      rw [hU, encard_iUnion_of_monotone]
      · congr 1
        funext K
        exact encard_biUnion_range (fun _ _ hkk' => Set.disjoint_left.2 fun _ h1 h2 =>
          hkk' (eq_of_mem_annulus h1.2.2 h2.2.2)) (K + 1)
      · intro K K' hKK' z hz
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz ⊢
        obtain ⟨k, hk, hz⟩ := hz
        exact ⟨k, by omega, hz⟩
    have hμkfin : ∀ k i, μk k (B i ∩ annulus k) < ⊤ := fun k i => measure_lt_top _ _
    have hgm : ∀ k, Measurable fun (ωk : Ωk k) (i : Fin m) => (Xk k ωk ∩ (B i ∩ annulus k)).encard :=
      fun k => measurable_pi_lambda _ fun i =>
        (hXk k).measurable_encard_inter _ ((hB i).inter (measurableSet_annulus k)) (hμkfin k i)
    have hVm : ∀ k, Measurable (V k) := fun k => (hgm k).comp (measurable_pi_apply k)
    have hind : iIndepFun V Q := iIndepFun_infinitePi hgm
    set ρ : ℕ → Fin m → ℝ≥0 := fun k i => (μk k (B i ∩ annulus k)).toNNReal with hρ
    have hlaw : ∀ k, HasLaw (V k) (poissonCountLaw (ρ k)) Q := by
      intro k
      have h1 := (hXk k).map_counts (fun i => B i ∩ annulus k) (fun i => (hB i).inter (measurableSet_annulus k))
        (hμkfin k) (fun i j hij => Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left (hd hij))
      exact HasLaw.comp ⟨(hgm k).aemeasurable, h1⟩
        ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval_infinitePi Pk k).map_eq⟩
    have hsumE : ∀ i, ∑' k, μk k (B i ∩ annulus k) = μ (B i) := by
      intro i
      have hmeas : ∀ k, MeasurableSet (B i ∩ annulus k) := fun k => (hB i).inter (measurableSet_annulus k)
      simp_rw [hμk _ _ (hmeas _), Set.inter_assoc, Set.inter_self]
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (pairwise_disjoint_inter_annulus (B i)) hmeas,
        ← Set.inter_iUnion, hμ, poissonIntensity_const_apply]
      congr 2
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iUnion, and_iff_left_iff_imp]
      exact fun _ => ⟨⌊‖z‖⌋₊, Nat.floor_le (norm_nonneg z), Nat.lt_floor_add_one _⟩
    have hsum : ∀ i, Summable fun k => ρ k i := fun i =>
      ENNReal.summable_toNNReal_of_tsum_ne_top (by rw [hsumE i]; exact (hμB i).ne)
    have htsum : ∀ i, ∑' k, ρ k i = (μ (B i)).toNNReal := fun i => by
      rw [hρ, ← ENNReal.tsum_toNNReal_eq (fun k => measure_ne_top _ _), hsumE i]
    have hW := hasLaw_iSup_sum hVm hind hlaw hsum
    have hfun : (fun ω i => (Y ω ∩ B i).encard) = fun ω i => ⨆ K, ∑ k ∈ Finset.range (K + 1), V k ω i := by
      funext ω i
      exact hcount ω i
    refine ⟨fun i => ?_, ?_⟩
    · simp_rw [hcount]
      exact Measurable.iSup fun K => Finset.measurable_sum _ fun k _ => (measurable_pi_apply i).comp (hVm k)
    · rw [hfun]
      convert hW using 2
      funext i
      exact (htsum i).symm
  have hmarg : ∀ B, MeasurableSet B → μ B < ⊤ →
      HasLaw (fun ω => (Y ω ∩ B).encard) ((poissonMeasure (μ B).toNNReal).map ((↑) : ℕ → ℕ∞)) Q := by
    intro B hB hμB
    have h := (key 1 (fun _ => B) (fun _ => hB) (fun _ => hμB) fun i j hij => absurd (Subsingleton.elim i j) hij).2
    refine HasLaw.comp ?_ h (Y := fun n : Fin 1 → ℕ∞ => n 0)
    refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    unfold poissonCountLaw
    rw [Measure.pi_map_eval]
    simp
  refine ⟨Π k, Ωk k, inferInstance, Q, inferInstance, Y, ⟨fun B hB hμB => ?_, hmarg, fun k B hB hμB hd => ?_⟩⟩
  · exact (key 1 (fun _ => B) (fun _ => hB) (fun _ => hμB) fun i j hij => absurd (Subsingleton.elim i j) hij).1 0
  · have h := key k B hB hμB hd
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (h.1 i).aemeasurable, h.2.map_eq]
    unfold poissonCountLaw
    congr 1
    funext i
    exact (hmarg (B i) (hB i) (hμB i)).map_eq.symm

/-- **`Prop31PoissonExistenceStep` holds**: for every sequence `t_n ≥ 0`, independent homogeneous Poisson processes of
intensities `t_n` on `ℝ²`, on the product space. -/
theorem prop31PoissonExistenceStep_holds : Prop31PoissonExistenceStep := by
  intro t _
  choose Ω mΩ P hP Y hY using fun n => exists_isPoissonPointProcess_const poissonExistence (t := t n)
  refine ⟨Π n, Ω n, inferInstance, Measure.infinitePi P, fun n ω => Y n (ω n), fun n => ?_⟩
  exact (hY n).comp_measurePreserving (measurePreserving_eval_infinitePi P n)

end HomogeneousExistence

/-- **Proposition 3.1** (`prop:longest-chain-convergence`; statement
`Prop31LongestChainStmt`: every `f ∈ L^∞_loc`, every coupling of the `X_{nf}`, all `B ∈ 𝓑` on one event) from the
literature input [Cal16, Theorem 3] (`LongestChainBoxInput`) alone. -/
theorem prop31_of_input (hI : LongestChainBoxInput) : Prop31LongestChainStmt.{u} :=
  prop31_of_input_existence hI prop31PoissonExistenceStep_holds

end ParetoPeeling
