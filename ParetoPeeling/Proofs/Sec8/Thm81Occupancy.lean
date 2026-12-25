import ParetoPeeling.Proofs.Sec8.Thm81Poisson
import Mathlib.Probability.Moments.SubGaussian

/-! Occupied cells in disjoint shells of a three-dimensional Poisson process. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace ParetoPeeling.Thm81

/-- A convenient bound on the void probability for cells of mean at least four. -/
lemma exp_neg_four_le : Real.exp (-4) ≤ 1 / 16 := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    rw [h4]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h16

/-- Disjoint cells of mean at least four produce at least one quarter good levels
with exponentially high probability, with eight cells per level. -/
theorem poisson3_measure_few_good_levels_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set Space3} {μ : Measure Space3} (hY : HigherDim.IsPoissonPointProcess P Y μ) (m : ℕ)
    (C : ℕ → Fin 8 → Set Space3) (hCm : ∀ ℓ c, MeasurableSet (C ℓ c)) (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hC4 : ∀ ℓ < m, ∀ c, ENNReal.ofReal 4 ≤ μ (C ℓ c))
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (G : Ω → Finset ℕ) (hG : ∀ ω, ∀ ℓ < m, (∀ c, (Y ω ∩ C ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 64))) := by
  classical
  set e : Fin m × Fin 8 ≃ Fin (m * 8) := finProdFinEquiv with he
  set B : Fin (m * 8) → Set Space3 := fun j => C (e.symm j).1 (e.symm j).2 with hB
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
  have hind := hY.iIndepFun_encard_inter (m * 8) B hBm hBfin hBdisj
  set N : Fin (m * 8) → Ω → ℕ∞ := fun j ω => (Y ω ∩ B j).encard with hN
  have hNm : ∀ j, Measurable (N j) := fun j => hY.measurable_encard_inter _ (hBm j) (hBfin j)
  set g : ℕ∞ → ℝ := fun k => if k = 0 then 1 else 0 with hg
  have hg01 : ∀ k, 0 ≤ g k ∧ g k ≤ 1 := fun k => by simp only [hg]; split_ifs <;> norm_num
  set Z : Fin (m * 8) → Ω → ℝ := fun j ω => g (N j ω) with hZ
  have hZm : ∀ j, Measurable (Z j) := fun j => by
    have := (Measurable.of_discrete (f := g)).comp (hNm j)
    exact this
  have hEZ : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / 16 := by
    intro j
    have hS : MeasurableSet {ω | N j ω = 0} := hNm j (measurableSet_singleton 0)
    have hZind : Z j = Set.indicator {ω | N j ω = 0} 1 := by
      funext ω
      simp only [hZ, hg, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    rw [hZind, integral_indicator_one hS, measureReal_def]
    have hset : {ω | N j ω = 0} = {ω | Y ω ∩ B j = ∅} := by
      ext ω
      simp [hN, Set.encard_eq_zero]
    rw [hset, poisson3_measure_inter_eq_empty hY (hBm j) (hBfin j), ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have h4 : 4 ≤ (μ (B j)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hBfin j).ne).1 (hC4 _ (e.symm j).1.isLt _)
    calc Real.exp (-(μ (B j)).toReal) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 16 := exp_neg_four_le
  have hcount : ∀ ω, (m : ℝ) - (G ω).card ≤ ∑ j, Z j ω := by
    intro ω
    have h1 : ∑ j, Z j ω = ∑ ℓ : Fin m, ∑ c : Fin 8, g ((Y ω ∩ C ℓ c).encard) := by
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
  set X' : Fin (m * 8) → Ω → ℝ := fun j ω => Z j ω - ∫ ω', Z j ω' ∂P with hX'
  have hindX' : iIndepFun X' P :=
    hind.comp (fun j k => g k - ∫ ω', Z j ω' ∂P) (fun j => Measurable.of_discrete)
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (m * 8))),
      HasSubgaussianMGF (X' j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ =>
    hasSubgaussianMGF_of_mem_Icc (hZm j).aemeasurable
      (ae_of_all _ fun ω => ⟨(hg01 _).1, (hg01 _).2⟩)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindX' hsub (ε := (m : ℝ) / 4) (by positivity)
  have hsubset : {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ⊆ {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_le] at hω ⊢
    have h1 := hcount ω
    have h2 : ∑ j, X' j ω = ∑ j, Z j ω - ∑ j, ∫ ω', Z j ω' ∂P := Finset.sum_sub_distrib _ _
    have h3 : ∑ j : Fin (m * 8), ∫ ω', Z j ω' ∂P ≤ ∑ j : Fin (m * 8), (1 / 16 : ℝ) :=
      Finset.sum_le_sum fun j _ => hEZ j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    rw [h2]
    linarith
  have hexp : -((m : ℝ) / 4) ^ 2 / (2 * ∑ j ∈ (Finset.univ : Finset (Fin (m * 8))),
      (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -((m : ℝ) / 64) := by
    simp only [sub_zero, nnnorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rcases eq_or_ne (m : ℝ) 0 with hm | hm
    · rw [hm]; ring
    · field_simp
      ring
  calc P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ P {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := measure_mono hsubset
    _ = ENNReal.ofReal (P.real {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 64))) := by
      refine ENNReal.ofReal_le_ofReal (hH.trans_eq ?_)
      rw [← hexp]
      push_cast
      rfl


end ParetoPeeling.Thm81
