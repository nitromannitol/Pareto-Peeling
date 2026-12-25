import ParetoPeeling.Steps.Thm81.PoissonOccupancyLower
import Mathlib.Probability.Moments.SubGaussian

/-! Occupied cells in disjoint shells of a three-dimensional Poisson process. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace ParetoPeeling.Thm81

/-- The void probability of a finite-intensity Poisson cell. -/
theorem poisson_measure_inter_eq_empty {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (HigherDim.Space d)} {μ : Measure (HigherDim.Space d)}
    (hX : HigherDim.IsPoissonPointProcess P X μ) {B : Set (HigherDim.Space d)}
    (hB : MeasurableSet B) (hμB : μ B < ∞) :
    P {ω | X ω ∩ B = ∅} = ENNReal.ofReal (Real.exp (-(μ B).toReal)) := by
  have hlaw := hX.hasLaw_encard_inter B hB hμB
  have hset : {ω | X ω ∩ B = ∅} = {ω | (X ω ∩ B).encard = 0} := by
    ext ω; simp [Set.encard_eq_zero]
  rw [hset, hlaw.measure_eq (p := fun n : ℕ∞ => n = 0) (MeasurableSet.of_discrete),
    Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {n : ℕ∞ | n = 0} = {0} := by
    ext n; simp
  rw [hpre, poissonMeasure_singleton]
  simp [ENNReal.coe_toNNReal_eq_toReal]

/-- Disjoint cells whose void probabilities are at most `1 / (2 * p)` produce at
least one quarter good levels with exponentially high probability. -/
theorem poisson_measure_few_good_levels_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (HigherDim.Space d)} {μ : Measure (HigherDim.Space d)} (hY : HigherDim.IsPoissonPointProcess P Y μ) (m p : ℕ) (hp : 0 < p)
    (C : ℕ → Fin p → Set (HigherDim.Space d)) (hCm : ∀ ℓ c, MeasurableSet (C ℓ c)) (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hCvoid : ∀ ℓ < m, ∀ c, Real.exp (-(μ (C ℓ c)).toReal) ≤ 1 / (2 * (p : ℝ)))
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (G : Ω → Finset ℕ) (hG : ∀ ω, ∀ ℓ < m, (∀ c, (Y ω ∩ C ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * (p : ℝ))))) := by
  classical
  set e : Fin m × Fin p ≃ Fin (m * p) := finProdFinEquiv with he
  set B : Fin (m * p) → Set (HigherDim.Space d) := fun j => C (e.symm j).1 (e.symm j).2 with hB
  have hBm : ∀ j, MeasurableSet (B j) := fun j => hCm _ _
  have hBfin : ∀ j, μ (B j) < ∞ := fun j => hCfin _ _
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro j j' hjj'
    apply hCdisj
    intro heq
    apply hjj'
    apply e.symm.injective
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Fin.ext heq.1) heq.2
  have hind := hY.iIndepFun_encard_inter (m * p) B hBm hBfin hBdisj
  set N : Fin (m * p) → Ω → ℕ∞ := fun j ω => (Y ω ∩ B j).encard with hN
  have hNm : ∀ j, Measurable (N j) := fun j => hY.measurable_encard_inter _ (hBm j) (hBfin j)
  set g : ℕ∞ → ℝ := fun k => if k = 0 then 1 else 0 with hg
  have hg01 : ∀ k, 0 ≤ g k ∧ g k ≤ 1 := fun k => by simp only [hg]; split_ifs <;> norm_num
  set Z : Fin (m * p) → Ω → ℝ := fun j ω => g (N j ω) with hZ
  have hZm : ∀ j, Measurable (Z j) := fun j => by
    have := (Measurable.of_discrete (f := g)).comp (hNm j)
    exact this
  have hEZ : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / (2 * (p : ℝ)) := by
    intro j
    have hS : MeasurableSet {ω | N j ω = 0} := hNm j (measurableSet_singleton 0)
    have hZind : Z j = Set.indicator {ω | N j ω = 0} 1 := by
      funext ω
      simp only [hZ, hg, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    rw [hZind, integral_indicator_one hS, measureReal_def]
    have hset : {ω | N j ω = 0} = {ω | Y ω ∩ B j = ∅} := by
      ext ω
      simp [hN, Set.encard_eq_zero]
    rw [hset, poisson_measure_inter_eq_empty hY (hBm j) (hBfin j), ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact hCvoid _ (e.symm j).1.isLt _
  have hcount : ∀ ω, (m : ℝ) - (G ω).card ≤ ∑ j, Z j ω := by
    intro ω
    have h1 : ∑ j, Z j ω = ∑ ℓ : Fin m, ∑ c : Fin p, g ((Y ω ∩ C ℓ c).encard) := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp [hZ, hN, hB]
    have h2 : (m : ℝ) - (G ω).card ≤ ∑ ℓ : Fin m, (1 - if (ℓ : ℕ) ∈ G ω then (1 : ℝ) else 0) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : ∑ ℓ : Fin m, (if (ℓ : ℕ) ∈ G ω then (1 : ℝ) else 0) ≤ (G ω).card := by
        rw [Fin.sum_univ_eq_sum_range (fun ℓ => if ℓ ∈ G ω then (1 : ℝ) else 0), Finset.sum_boole]
        exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
      linarith
    rw [h1]
    refine h2.trans (Finset.sum_le_sum fun ℓ _ => ?_)
    split_ifs with hℓ
    · rw [sub_self]
      exact Finset.sum_nonneg fun c _ => (hg01 _).1
    · have : ¬ ∀ c, (Y ω ∩ C ℓ c).Nonempty := fun h => hℓ (hG ω ℓ ℓ.isLt h)
      obtain ⟨c, hc⟩ : ∃ c, ¬ (Y ω ∩ C ℓ c).Nonempty := by
        by_contra hcon
        exact this fun c => by_contra fun hc => hcon ⟨c, hc⟩
      have hgc : g ((Y ω ∩ C ℓ c).encard) = 1 := by
        simp [hg, Set.not_nonempty_iff_eq_empty.1 hc]
      calc (1 : ℝ) - 0 = g ((Y ω ∩ C ℓ c).encard) := by rw [hgc]; ring
        _ ≤ ∑ c, g ((Y ω ∩ C ℓ c).encard) :=
          Finset.single_le_sum (f := fun c => g ((Y ω ∩ C ℓ c).encard)) (fun c _ => (hg01 _).1)
            (Finset.mem_univ c)
  set X' : Fin (m * p) → Ω → ℝ := fun j ω => Z j ω - ∫ ω', Z j ω' ∂P with hX'
  have hindX' : iIndepFun X' P :=
    hind.comp (fun j k => g k - ∫ ω', Z j ω' ∂P) (fun j => Measurable.of_discrete)
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (m * p))),
      HasSubgaussianMGF (X' j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ =>
    hasSubgaussianMGF_of_mem_Icc (hZm j).aemeasurable
      (ae_of_all _ fun ω => ⟨(hg01 _).1, (hg01 _).2⟩)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindX' hsub (ε := (m : ℝ) / 4) (by positivity)
  have hsubset : {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ⊆ {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_le] at hω ⊢
    have h1 := hcount ω
    have h2 : ∑ j, X' j ω = ∑ j, Z j ω - ∑ j, ∫ ω', Z j ω' ∂P := Finset.sum_sub_distrib _ _
    have h3 : ∑ j : Fin (m * p), ∫ ω', Z j ω' ∂P ≤ ∑ j : Fin (m * p), (1 / (2 * (p : ℝ)) : ℝ) :=
      Finset.sum_le_sum fun j _ => hEZ j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    have hmul : (m : ℝ) * (p : ℝ) * (1 / (2 * (p : ℝ))) = (m : ℝ) / 2 := by
      field_simp
    rw [hmul] at h3
    rw [h2]
    linarith
  have hexp : -((m : ℝ) / 4) ^ 2 / (2 * ∑ j ∈ (Finset.univ : Finset (Fin (m * p))),
      (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -((m : ℝ) / (8 * (p : ℝ))) := by
    simp only [sub_zero, nnnorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    rcases eq_or_ne (m : ℝ) 0 with hm | hm
    · rw [hm]; ring
    · field_simp
      ring
  calc P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ P {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := measure_mono hsubset
    _ = ENNReal.ofReal (P.real {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * (p : ℝ))))) := by
      refine ENNReal.ofReal_le_ofReal (hH.trans_eq ?_)
      rw [← hexp]
      push_cast
      rfl


/-- A logarithmic lower bound on each cell's mean implies the shell
occupancy estimate. -/
theorem poisson_measure_few_good_levels_le_of_mean {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (HigherDim.Space d)} {μ : Measure (HigherDim.Space d)}
    (hY : HigherDim.IsPoissonPointProcess P Y μ) (m p : ℕ) (hp : 0 < p)
    (C : ℕ → Fin p → Set (HigherDim.Space d))
    (hCm : ∀ ℓ c, MeasurableSet (C ℓ c)) (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hCmean : ∀ ℓ < m, ∀ c, Real.log (2 * (p : ℝ)) ≤ (μ (C ℓ c)).toReal)
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (G : Ω → Finset ℕ) (hG : ∀ ω, ∀ ℓ < m, (∀ c, (Y ω ∩ C ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * (p : ℝ))))) := by
  apply poisson_measure_few_good_levels_le hY m p hp C hCm hCfin ?_ hCdisj G hG
  intro ℓ hℓ c
  have hp' : (0 : ℝ) < 2 * (p : ℝ) := by exact mul_pos (by norm_num) (by exact_mod_cast hp)
  calc
    Real.exp (-(μ (C ℓ c)).toReal) ≤ Real.exp (-Real.log (2 * (p : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (hCmean ℓ hℓ c))
    _ = 1 / (2 * (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp', one_div]


end ParetoPeeling.Thm81
