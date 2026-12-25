import ParetoPeeling.Steps.Thm81.NatTailIntegral
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Mean--median estimate for integer observables from deviation bounds

For an integer-valued observable `Z` and an integer `m` whose upper and lower deviations
are bounded by Talagrand-type exponentials, the mean of `Z` differs from `m` by at most
`δ T + 2`, uniformly in the law, once `m ≤ C₁ T` and `T` is large.
This is the mean--median estimate in the form used for the chain-shape limit. No external input is used here. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- The mean of a natural-valued observable is the sum of its strict tail probabilities. -/
theorem integral_natCast_eq_tsum_tailReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : AEMeasurable Z P) :
    ∫ ω, (Z ω : ℝ) ∂P = ∑' j : ℕ, P.real {ω | j < Z ω} := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (Z ω))
    ((Measurable.of_discrete : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable
      hZ).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [lintegral_natCast_eq_tsum_tail hZ, ENNReal.tsum_toReal_eq (fun j => measure_ne_top _ _)]
  rfl

/-- Geometric sum of shifted exponentials. -/
theorem tsum_exp_neg_mul_add_eq {γ a : ℝ} (hγ : 0 < γ) :
    ∑' i : ℕ, Real.exp (-(γ * ((i : ℝ) + a))) = Real.exp (-(γ * a)) / (1 - Real.exp (-γ)) := by
  have hr : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h0 : 0 ≤ Real.exp (-γ) := (Real.exp_pos _).le
  have hterm : ∀ i : ℕ, Real.exp (-(γ * ((i : ℝ) + a))) =
      Real.exp (-(γ * a)) * Real.exp (-γ) ^ i := by
    intro i
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 hr, div_eq_mul_inv]

/-- Summability of shifted exponentials. -/
theorem summable_exp_neg_mul_add {γ a : ℝ} (hγ : 0 < γ) :
    Summable (fun i : ℕ => Real.exp (-(γ * ((i : ℝ) + a)))) := by
  have hr : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h0 : 0 ≤ Real.exp (-γ) := (Real.exp_pos _).le
  have hterm : ∀ i : ℕ, Real.exp (-(γ * ((i : ℝ) + a))) =
      Real.exp (-(γ * a)) * Real.exp (-γ) ^ i := by
    intro i
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hterm]
  exact (summable_geometric_of_lt_one h0 hr).mul_left _

/-- Comparison of a quadratic-over-linear exponent with a linear one, once the linear
term dominates the integer `m`. -/
theorem gamma_mul_le_sq_div {m : ℕ} {C₁ δ T k : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁)
    (hT : 0 < T) (hk : δ * T < k) (hm : (m : ℝ) ≤ C₁ * T) :
    (1 / (4 * (C₁ / δ + 1))) * k ≤ k ^ 2 / (4 * ((m : ℝ) + k)) := by
  have hδT : 0 < δ * T := mul_pos hδ hT
  have hk0 : 0 < k := lt_trans hδT hk
  have hmk : (m : ℝ) ≤ C₁ / δ * k := by
    have h1 : C₁ * T ≤ C₁ / δ * k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith
    linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hmk hk0.le]

/-- A single upper deviation bound gives a geometric tail for the strict tails. -/
theorem summable_tail_of_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ} (m : ℕ)
    (hU : ∀ k : ℕ, 1 ≤ k → P.real {ω | m + k ≤ Z ω} ≤
      2 * Real.exp (-((k : ℝ) ^ 2) / (4 * ((m : ℝ) + k)))) :
    Summable (fun j : ℕ => P.real {ω | j < Z ω}) := by
  rw [← summable_nat_add_iff m]
  have hc : (0 : ℝ) < 1 / (4 * ((m : ℝ) + 1)) := by positivity
  refine Summable.of_nonneg_of_le (fun i => measureReal_nonneg) (fun i => ?_)
    ((summable_exp_neg_mul_add (a := 1) hc).mul_left 2)
  have hset : {ω | i + m < Z ω} = {ω | m + (i + 1) ≤ Z ω} := by
    ext ω
    simp only [mem_setOf_eq]
    omega
  show P.real {ω | i + m < Z ω} ≤ _
  rw [hset]
  refine (hU (i + 1) (by omega)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  push_cast
  have hk1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : 1 / (4 * ((m : ℝ) + 1)) * ((i : ℝ) + 1) ≤
      ((i : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + ((i : ℝ) + 1))) := by
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ (i : ℝ) + 1))
      (sub_nonneg.2 hk1)]
  have hneg : -(((i : ℝ) + 1) ^ 2) / (4 * ((m : ℝ) + ((i : ℝ) + 1))) =
      -(((i : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + ((i : ℝ) + 1)))) := by ring
  rw [hneg]
  linarith

/-- **Mean--median estimate.** For an integer observable `Z` with median-independent
Talagrand-type upper and lower deviation bounds around an integer `m ≤ C₁ T`, the mean of `Z`
differs from `m` by at most `δ T + 2`, once `T` is large (the threshold depends only on
`δ` and `C₁`, not on the law). -/
theorem natMean_sub_median_le {δ C₁ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁) :
    ∃ T₂ : ℝ, ∀ T : ℝ, T₂ ≤ T → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Z : Ω → ℕ) (m : ℕ), AEMeasurable Z P → (m : ℝ) ≤ C₁ * T →
      (∀ k : ℕ, 1 ≤ k → P.real {ω | m + k ≤ Z ω} ≤
        2 * Real.exp (-((k : ℝ) ^ 2) / (4 * ((m : ℝ) + k)))) →
      (∀ k : ℕ, 1 ≤ k → k ≤ m → P.real {ω | Z ω + k ≤ m} ≤
        2 * Real.exp (-((k : ℝ) ^ 2) / (4 * (m : ℝ)))) →
      |(∫ ω, (Z ω : ℝ) ∂P) - m| ≤ δ * T + 2 := by
  set γ : ℝ := 1 / (4 * (C₁ / δ + 1)) with hγdef
  have hγ : 0 < γ := by positivity
  set β : ℝ := δ ^ 2 / (4 * C₁) with hβdef
  have hβ : 0 < β := by positivity
  have hr : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hA : Tendsto (fun T : ℝ => (2 / (1 - Real.exp (-γ))) * Real.exp (-(γ * (δ * T))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-(γ * (δ * T)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hγ (Tendsto.const_mul_atTop hδ tendsto_id)))
    simpa using h1.const_mul (2 / (1 - Real.exp (-γ)))
  have hB : Tendsto (fun T : ℝ => (2 * C₁ / β) * ((β * T) * Real.exp (-(β * T))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (β * T) ^ 1 * Real.exp (-(β * T))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (Tendsto.const_mul_atTop hβ tendsto_id)
    simpa using h1.const_mul (2 * C₁ / β)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.1
    ((hA.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (hB.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  refine ⟨max T₂ 1, fun T hT Ω _ P _ Z m hZ hm hU hL => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  obtain ⟨hAT, hBT⟩ := hT₂ T (le_trans (le_max_left _ _) hT)
  set q : ℕ → ℝ := fun j => P.real {ω | j < Z ω} with hqdef
  have hsum : Summable q := summable_tail_of_upper m hU
  have hmean : ∫ ω, (Z ω : ℝ) ∂P = ∑' j, q j := integral_natCast_eq_tsum_tailReal hZ
  set J : ℕ := ⌈δ * T⌉₊ with hJdef
  have hJ1 : δ * T ≤ (J : ℝ) := Nat.le_ceil _
  have hJ2 : (J : ℝ) < δ * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr0 : 0 ≤ 1 - Real.exp (-γ) := by linarith
  -- upper bound
  have hup : ∑' j, q j ≤ (m : ℝ) + J + (2 / (1 - Real.exp (-γ))) * Real.exp (-(γ * (δ * T))) := by
    have hsplit := hsum.sum_add_tsum_nat_add (m + J)
    have hfin : ∑ j ∈ Finset.range (m + J), q j ≤ (m : ℝ) + J := by
      calc ∑ j ∈ Finset.range (m + J), q j ≤ ∑ _j ∈ Finset.range (m + J), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => measureReal_le_one
        _ = (m : ℝ) + J := by simp
    have htail : ∑' i, q (i + (m + J)) ≤
        (2 / (1 - Real.exp (-γ))) * Real.exp (-(γ * (δ * T))) := by
      have hterm : ∀ i : ℕ, q (i + (m + J)) ≤
          2 * Real.exp (-(γ * ((i : ℝ) + ((J : ℝ) + 1)))) := by
        intro i
        have hset : {ω | i + (m + J) < Z ω} = {ω | m + (J + i + 1) ≤ Z ω} := by
          ext ω
          simp only [mem_setOf_eq]
          omega
        show P.real {ω | i + (m + J) < Z ω} ≤ _
        rw [hset]
        have hk : ((J + i + 1 : ℕ) : ℝ) = (i : ℝ) + ((J : ℝ) + 1) := by push_cast; ring
        have hbound := hU (J + i + 1) (by omega)
        rw [hk] at hbound
        refine hbound.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.2
        have hkey := gamma_mul_le_sq_div (m := m) hδ hC₁ hTpos
          (k := (i : ℝ) + ((J : ℝ) + 1)) (by linarith) hm
        have hneg : -(((i : ℝ) + ((J : ℝ) + 1)) ^ 2) / (4 * ((m : ℝ) + ((i : ℝ) + ((J : ℝ) + 1))))
            = -(((i : ℝ) + ((J : ℝ) + 1)) ^ 2 /
                (4 * ((m : ℝ) + ((i : ℝ) + ((J : ℝ) + 1))))) := by ring
        rw [hneg]
        linarith
      calc ∑' i, q (i + (m + J)) ≤ ∑' i : ℕ, 2 * Real.exp (-(γ * ((i : ℝ) + ((J : ℝ) + 1)))) :=
            Summable.tsum_le_tsum hterm ((summable_nat_add_iff (m + J)).2 hsum)
              ((summable_exp_neg_mul_add hγ).mul_left 2)
        _ = 2 * (Real.exp (-(γ * ((J : ℝ) + 1))) / (1 - Real.exp (-γ))) := by
            rw [tsum_mul_left, tsum_exp_neg_mul_add_eq hγ]
        _ ≤ (2 / (1 - Real.exp (-γ))) * Real.exp (-(γ * (δ * T))) := by
            have hexp : Real.exp (-(γ * ((J : ℝ) + 1))) ≤ Real.exp (-(γ * (δ * T))) := by
              apply Real.exp_le_exp.2
              have : γ * (δ * T) ≤ γ * ((J : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) hγ.le
              linarith
            have h2 : (0 : ℝ) ≤ 2 / (1 - Real.exp (-γ)) := div_nonneg (by norm_num) hr0
            calc 2 * (Real.exp (-(γ * ((J : ℝ) + 1))) / (1 - Real.exp (-γ)))
                = (2 / (1 - Real.exp (-γ))) * Real.exp (-(γ * ((J : ℝ) + 1))) := by ring
              _ ≤ (2 / (1 - Real.exp (-γ))) * Real.exp (-(γ * (δ * T))) :=
                  mul_le_mul_of_nonneg_left hexp h2
    linarith
  -- lower bound
  have hlow : (m : ℝ) - J - (2 * C₁ / β) * ((β * T) * Real.exp (-(β * T))) ≤ ∑' j, q j := by
    have hsub : ∑ j ∈ Finset.range (m - J), q j ≤ ∑' j, q j :=
      Summable.sum_le_tsum _ (fun j _ => measureReal_nonneg) hsum
    have hterm : ∀ i ∈ Finset.range (m - J), 1 - 2 * Real.exp (-(β * T)) ≤ q i := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : i + J < m := by omega
      have hset : {ω | Z ω + (m - i) ≤ m} = {ω | Z ω ≤ i} := by
        ext ω
        simp only [mem_setOf_eq]
        omega
      have hbound := hL (m - i) (by omega) (by omega)
      rw [hset] at hbound
      have hJx : (J : ℝ) + 1 ≤ ((m - i : ℕ) : ℝ) := by
        have h' : J + 1 ≤ m - i := by omega
        exact_mod_cast h'
      have hx : δ * T < ((m - i : ℕ) : ℝ) := by linarith
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hδT : 0 < δ * T := mul_pos hδ hTpos
      have hexp : -(((m - i : ℕ) : ℝ) ^ 2) / (4 * (m : ℝ)) ≤ -(β * T) := by
        have h1 : (δ * T) ^ 2 ≤ ((m - i : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ hδT.le hx.le 2
        have h2 : (δ * T) ^ 2 / (4 * (m : ℝ)) ≤ ((m - i : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have h3 : (δ * T) ^ 2 / (4 * C₁ * T) ≤ (δ * T) ^ 2 / (4 * (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have h4 : (δ * T) ^ 2 / (4 * C₁ * T) = β * T := by
          rw [hβdef]
          field_simp
        have h5 : -(((m - i : ℕ) : ℝ) ^ 2) / (4 * (m : ℝ)) =
            -(((m - i : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ))) := by ring
        rw [h5]
        linarith
      have hbound2 : P.real {ω | Z ω ≤ i} ≤ 2 * Real.exp (-(β * T)) := by
        refine hbound.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.2 hexp
      have hnm : NullMeasurableSet {ω | Z ω ≤ i} P :=
        hZ.nullMeasurableSet_preimage (measurableSet_Iic (a := i))
      have hc : {ω | i < Z ω} = {ω | Z ω ≤ i}ᶜ := by
        ext ω
        simp only [mem_setOf_eq, mem_compl_iff, not_le]
      have hqi : q i = 1 - P.real {ω | Z ω ≤ i} := by
        show P.real {ω | i < Z ω} = _
        rw [hc, measureReal_compl₀ hnm]
        simp
      linarith
    have hcard : ∑ _i ∈ Finset.range (m - J), (1 - 2 * Real.exp (-(β * T))) ≤
        ∑ i ∈ Finset.range (m - J), q i := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcard
    have hM1 : (m : ℝ) - J ≤ ((m - J : ℕ) : ℝ) := by
      rcases le_total J m with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h]
        have : (m : ℝ) ≤ J := by exact_mod_cast h
        simp only [Nat.cast_zero]
        linarith
    have hM2 : ((m - J : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m J
    have he0 : 0 ≤ Real.exp (-(β * T)) := (Real.exp_pos _).le
    have hBeq : (2 * C₁ / β) * ((β * T) * Real.exp (-(β * T))) =
        2 * (C₁ * T) * Real.exp (-(β * T)) := by
      field_simp
    have hme : (m : ℝ) * Real.exp (-(β * T)) ≤ (C₁ * T) * Real.exp (-(β * T)) :=
      mul_le_mul_of_nonneg_right hm he0
    have h6 : (m : ℝ) - J - 2 * (m : ℝ) * Real.exp (-(β * T)) ≤
        ((m - J : ℕ) : ℝ) * (1 - 2 * Real.exp (-(β * T))) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hM2) he0]
    rw [hBeq]
    linarith
  rw [hmean, abs_sub_le_iff]
  constructor <;> linarith

end ParetoPeeling.HigherDim
