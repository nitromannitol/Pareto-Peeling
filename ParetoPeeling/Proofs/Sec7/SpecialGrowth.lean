import ParetoPeeling.Steps.Sec7.Lemma77
import ParetoPeeling.Proofs.Sec7.BoxGrowth
import ParetoPeeling.Steps.Sec3.Prop31
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Steps.Sec2.Prop21

/-! # Proof of Lemma 7.7 (special planar growth)

Proofs of the steps stated in `ParetoPeeling.Steps.Sec7.Lemma77`:
* the orthonormal frame `(q/‖q‖, q^⊥/‖q^⊥‖)` (`frameBasis`) and the area `α β / 4` of a rotated cell
  (`volume_specialGrowthCell`: the coordinate map of an orthonormal basis preserves Lebesgue measure);
* `measure_lt_card_specialGoodLevels_le`: Hoeffding's inequality for the `2 m` independent indicators of empty cells
  (the two-cell version of `measure_lt_card_goodLevels_le` of Lemma 7.4);
* `lemma77CellCountStep_holds`: the counting step, by the Borel-Cantelli lemma over the countable family
  `(q', x₀, a, b) ∈ 𝒟 × ℚ² × ℚ × ℚ`;
* `lemma77Monotone : Lemma77MonotoneStmt` and `lemma77 : Lemma77SpecialPlanarGrowthStmt`, from Theorem 2.1
  (`thm21`) and Proposition 2.1 (`prop21_of_thm21`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal NNReal

universe u

namespace ParetoPeeling

/-! ### The orthonormal frame of `q` and the area of a cell -/

/-- The orthonormal frame `(q/‖q‖, q^⊥/‖q^⊥‖)` of the coordinates `σ, τ` (`frameS`, `frameT`). -/
noncomputable def frameVec (q : Plane) : Fin 2 → Plane := ![‖q‖⁻¹ • q, ‖perp q‖⁻¹ • perp q]

lemma orthonormal_frameVec {q : Plane} (hq : q ≠ 0) : Orthonormal ℝ (frameVec q) := by
  have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hpq : ‖perp q‖ = ‖q‖ := norm_perp' q
  have h01 : ⟪q, perp q⟫_ℝ = 0 := inner_self_perp q
  have h10 : ⟪perp q, q⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have hqq : ⟪q, q⟫_ℝ = ‖q‖ ^ 2 := real_inner_self_eq_norm_sq q
  have hpp : ⟪perp q, perp q⟫_ℝ = ‖q‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, hpq]
  have e0 : frameVec q 0 = ‖q‖⁻¹ • q := rfl
  have e1 : frameVec q 1 = ‖perp q‖⁻¹ • perp q := rfl
  have hk : ‖q‖⁻¹ * (‖q‖⁻¹ * ‖q‖ ^ 2) = 1 := by field_simp
  simp only [orthonormal_iff_ite, Fin.forall_fin_two, e0, e1, real_inner_smul_left, real_inner_smul_right,
    hpq, h01, h10, hqq, hpp, mul_zero, hk]
  simp

/-- The orthonormal basis `(q/‖q‖, q^⊥/‖q^⊥‖)` of the plane, for `q ≠ 0`. -/
noncomputable def frameBasis {q : Plane} (hq : q ≠ 0) : OrthonormalBasis (Fin 2) ℝ Plane :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_frameVec hq) (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_frameVec hq)

lemma frameBasis_apply {q : Plane} (hq : q ≠ 0) (i : Fin 2) : frameBasis hq i = frameVec q i := by
  simp [frameBasis]

lemma frameBasis_repr_zero {q : Plane} (hq : q ≠ 0) (z : Plane) : (frameBasis hq).repr z 0 = frameS q z := by
  rw [OrthonormalBasis.repr_apply_apply, frameBasis_apply]
  simp only [frameVec, Matrix.cons_val_zero, real_inner_smul_left, frameS, real_inner_comm z q]

lemma frameBasis_repr_one {q : Plane} (hq : q ≠ 0) (z : Plane) : (frameBasis hq).repr z 1 = frameT q z := by
  rw [OrthonormalBasis.repr_apply_apply, frameBasis_apply]
  simp only [frameVec, Matrix.cons_val_one, Matrix.cons_val_fin_one, real_inner_smul_left, frameT,
    real_inner_comm z (perp q)]

/-- A cell is closed. -/
lemma isClosed_specialGrowthCell (q x₀ : Plane) (α β : ℝ) (ℓ : ℕ) (c : Fin 2) :
    IsClosed (specialGrowthCell q x₀ α β ℓ c) := by
  have hS : Continuous fun z : Plane => frameS q (z - x₀) :=
    continuous_const.mul ((continuous_id.sub continuous_const).inner continuous_const)
  have hT : Continuous fun z : Plane => frameT q (z - x₀) :=
    continuous_const.mul ((continuous_id.sub continuous_const).inner continuous_const)
  exact (isClosed_le continuous_const (continuous_const.mul hS)).inter
    ((isClosed_le (continuous_const.mul hS) continuous_const).inter
      ((isClosed_le continuous_const hT.neg).inter (isClosed_le hT.neg continuous_const)))

/-- **The area of a cell** is `(α/2)(β/2)`: in the orthonormal frame of `q` it is a rectangle of sides `α/2`,
`β/2`, and the coordinate map of an orthonormal basis preserves Lebesgue measure. -/
lemma volume_specialGrowthCell {q : Plane} (hq : q ≠ 0) (x₀ : Plane) {α β : ℝ} (ℓ : ℕ) (c : Fin 2) :
    volume (specialGrowthCell q x₀ α β ℓ c) = ENNReal.ofReal (α / 2) * ENNReal.ofReal (β / 2) := by
  set b := frameBasis hq
  have key : ∀ I J : Set ℝ, MeasurableSet I → MeasurableSet J →
      specialGrowthCell q x₀ α β ℓ c = x₀ +ᵥ (b.repr ⁻¹' {y : Plane | y 0 ∈ I ∧ y 1 ∈ J}) →
      volume (specialGrowthCell q x₀ α β ℓ c) = volume I * volume J := by
    intro I J hI hJ h
    have hS : MeasurableSet {y : Plane | y 0 ∈ I ∧ y 1 ∈ J} :=
      ((continuous_coord 0).measurable hI).inter ((continuous_coord 1).measurable hJ)
    rw [h, measure_vadd, b.measurePreserving_repr.measure_preimage hS.nullMeasurableSet,
      volume_coordBox hI hJ]
  have hJ : ∀ z : Plane, (((ℓ : ℝ) + 1) * β ≤ -frameT q (z - x₀) ∧ -frameT q (z - x₀) ≤ ((ℓ : ℝ) + 1) * β + β / 2)
      ↔ frameT q (z - x₀) ∈ Set.Icc (-(((ℓ : ℝ) + 1) * β + β / 2)) (-(((ℓ : ℝ) + 1) * β)) := by
    intro z
    rw [Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rcases cellSign_eq c with hc | hc
  · rw [key (Set.Icc (((ℓ : ℝ) + 1) * α) (((ℓ : ℝ) + 1) * α + α / 2))
      (Set.Icc (-(((ℓ : ℝ) + 1) * β + β / 2)) (-(((ℓ : ℝ) + 1) * β))) measurableSet_Icc measurableSet_Icc ?_,
      Real.volume_Icc, Real.volume_Icc]
    · congr 2 <;> ring
    · ext z
      rw [mem_vadd_set_iff_sub_mem, Set.mem_preimage, Set.mem_setOf_eq, frameBasis_repr_zero,
        frameBasis_repr_one, ← hJ, Set.mem_Icc]
      simp only [specialGrowthCell, Set.mem_setOf_eq, hc, one_mul]
      tauto
  · rw [key (Set.Icc (-(((ℓ : ℝ) + 1) * α + α / 2)) (-(((ℓ : ℝ) + 1) * α)))
      (Set.Icc (-(((ℓ : ℝ) + 1) * β + β / 2)) (-(((ℓ : ℝ) + 1) * β))) measurableSet_Icc measurableSet_Icc ?_,
      Real.volume_Icc, Real.volume_Icc]
    · congr 2 <;> ring
    · ext z
      rw [mem_vadd_set_iff_sub_mem, Set.mem_preimage, Set.mem_setOf_eq, frameBasis_repr_zero,
        frameBasis_repr_one, ← hJ, Set.mem_Icc]
      simp only [specialGrowthCell, Set.mem_setOf_eq, hc, neg_one_mul]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨by linarith, by linarith, h3, h4⟩

/-- Distinct cells are disjoint: two levels are separated in `-τ` (gap `β/2`), the two cells of one level by the
sign of `σ`. -/
lemma specialGrowthCell_disjoint {q x₀ : Plane} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {ℓ ℓ' : ℕ} {c c' : Fin 2}
    (hne : (ℓ, c) ≠ (ℓ', c')) :
    Disjoint (specialGrowthCell q x₀ α β ℓ c) (specialGrowthCell q x₀ α β ℓ' c') := by
  rw [Set.disjoint_left]
  rintro z ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    have hcc : c ≠ c' := fun h => hne (by rw [h])
    have hsign : cellSign c = -cellSign c' := by
      fin_cases c <;> fin_cases c' <;> simp_all [cellSign]
    rw [hsign] at a1
    have : 0 < ((ℓ : ℝ) + 1) * α := by positivity
    linarith
  · rcases Nat.lt_or_gt_of_ne hℓ with h | h
    · have h1 : (ℓ : ℝ) + 1 ≤ ℓ' := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right h1 hβ.le
      linarith
    · have h1 : (ℓ' : ℝ) + 1 ≤ ℓ := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right h1 hβ.le
      linarith

/-- The steps satisfy `α_n β_n = h_n²` (the transformation `T` of Lemma 7.5 has `det T = 1`). -/
lemma specialGrowthStepS_mul_stepT {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) (n : ℕ) :
    specialGrowthStepS a b t n * specialGrowthStepT a b t n = specialGrowthSide t n ^ 2 := by
  have hsq : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hb.le ha.le), div_mul_div_comm, mul_comm b a,
      div_self (mul_ne_zero ha.ne' hb.ne'), Real.sqrt_one]
  unfold specialGrowthStepS specialGrowthStepT
  linear_combination specialGrowthSide t n ^ 2 * hsq

/-- The mean of a cell is at least `3`: on `x₀ + D^{q}_-[a, b] ⊆ {f > f(x₀)/2}` the intensity is
`n f ≥ n f(x₀)/2`, and the cell has area `α_n β_n / 4 = h_n²/4 = 6/(n f(x₀))`. -/
lemma ofReal_three_le_poissonIntensity_specialGrowthCell {U : Set Plane} {f : Plane → ℝ} {q x₀ : Plane}
    (hq : q ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 0 < n) (hfx₀ : 0 < f x₀)
    (hbox : x₀ +ᵥ lowerRect q a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x}) {ℓ : ℕ} (c : Fin 2)
    (hα : 0 < specialGrowthStepS a b (f x₀) n)
    (hsub : specialGrowthCell q x₀ (specialGrowthStepS a b (f x₀) n) (specialGrowthStepT a b (f x₀) n) ℓ c ⊆
      x₀ +ᵥ lowerRect q a b) :
    ENNReal.ofReal 3 ≤ poissonIntensity U (fun x => (n : ℝ) * f x)
      (specialGrowthCell q x₀ (specialGrowthStepS a b (f x₀) n) (specialGrowthStepT a b (f x₀) n) ℓ c) := by
  set α := specialGrowthStepS a b (f x₀) n with hαdef
  set β := specialGrowthStepT a b (f x₀) n with hβdef
  set C := specialGrowthCell q x₀ α β ℓ c with hCdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hBm : MeasurableSet C := (isClosed_specialGrowthCell q x₀ α β ℓ c).measurableSet
  have hBU : C ∩ U = C := Set.inter_eq_left.2 fun z hz => (hbox (hsub hz)).1
  rw [poissonIntensity_apply _ _ hBm, hBU]
  have hvol : volume C = ENNReal.ofReal (α / 2) * ENNReal.ofReal (β / 2) := volume_specialGrowthCell hq x₀ ℓ c
  have hαβ : α * β = specialGrowthSide (f x₀) n ^ 2 := specialGrowthStepS_mul_stepT ha hb _ _
  have hL2 : specialGrowthScale (f x₀) ^ 2 = 24 / f x₀ := Real.sq_sqrt (by positivity)
  have hn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  have hh2 : specialGrowthSide (f x₀) n ^ 2 = 24 / f x₀ / n := by
    rw [specialGrowthSide, div_pow, hL2, hn2]
  calc ENNReal.ofReal 3 = ENNReal.ofReal ((n : ℝ) * (f x₀ / 2)) * volume C := by
        rw [hvol, ← ENNReal.ofReal_mul (div_nonneg hα.le (by norm_num)),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (n : ℝ) * (f x₀ / 2) * (α / 2 * (β / 2)) = n * f x₀ * (α * β) / 8 := by ring
        rw [this, hαβ, hh2]
        field_simp
        norm_num
    _ = ∫⁻ _ in C, ENNReal.ofReal ((n : ℝ) * (f x₀ / 2)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in C, ENNReal.ofReal ((n : ℝ) * f x) :=
        setLIntegral_mono' hBm fun x hx => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hbox (hsub hx)).2.le hn'.le)

/-! ### Hoeffding's inequality for the good levels -/

/-- **Hoeffding bound for the good levels, two cells per level** (used in place of the strong law of large numbers,
as for Lemma 7.4): let `Y` be a Poisson point process with mean measure `μ`, and `C ℓ c` (`ℓ < m`,
`c : Fin 2`) pairwise disjoint measurable cells of finite mean measure `≥ 3`. If `G ω` contains every level `ℓ < m`
whose two cells meet `Y ω`, then `P(4 #G < m) ≤ exp(-m/16)`. The `2m` indicators of empty cells are independent with
mean `e^{-μ(C)} ≤ 1/8`; at most `Z` levels are bad, `Z` their sum, and Hoeffding's inequality gives
`P(Z - E Z ≥ m/4) ≤ exp(-(m/4)²/m)`. -/
theorem measure_lt_card_specialGoodLevels_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Set Plane} {μ : Measure Plane} (hY : IsPoissonPointProcess P Y μ) (m : ℕ)
    (C : ℕ → Fin 2 → Set Plane) (hCm : ∀ ℓ c, MeasurableSet (C ℓ c)) (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hC3 : ∀ ℓ < m, ∀ c, ENNReal.ofReal 3 ≤ μ (C ℓ c))
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (G : Ω → Finset ℕ) (hG : ∀ ω, ∀ ℓ < m, (∀ c, (Y ω ∩ C ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 16))) := by
  classical
  set e : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv with he
  set B : Fin (m * 2) → Set Plane := fun j => C (e.symm j).1 (e.symm j).2 with hB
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
  have hind := hY.iIndepFun_encard_inter (m * 2) B hBm hBfin hBdisj
  set N : Fin (m * 2) → Ω → ℕ∞ := fun j ω => (Y ω ∩ B j).encard with hN
  have hNm : ∀ j, Measurable (N j) := fun j => hY.measurable_encard_inter _ (hBm j) (hBfin j)
  set g : ℕ∞ → ℝ := fun k => if k = 0 then 1 else 0 with hg
  have hg01 : ∀ k, 0 ≤ g k ∧ g k ≤ 1 := fun k => by simp only [hg]; split_ifs <;> norm_num
  set Z : Fin (m * 2) → Ω → ℝ := fun j ω => g (N j ω) with hZ
  have hZm : ∀ j, Measurable (Z j) := fun j => by
    have := (Measurable.of_discrete (f := g)).comp (hNm j)
    exact this
  have hEZ : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / 8 := by
    intro j
    have hS : MeasurableSet {ω | N j ω = 0} := hNm j (measurableSet_singleton 0)
    have hZind : Z j = Set.indicator {ω | N j ω = 0} 1 := by
      funext ω
      simp only [hZ, hg, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    rw [hZind, integral_indicator_one hS, measureReal_def]
    have hset : {ω | N j ω = 0} = {ω | Y ω ∩ B j = ∅} := by
      ext ω
      simp [hN, Set.encard_eq_zero]
    rw [hset, hY.measure_inter_eq_empty (hBm j) (hBfin j), ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have h3 : 3 ≤ (μ (B j)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hBfin j).ne).1 (hC3 _ (e.symm j).1.isLt _)
    calc Real.exp (-(μ (B j)).toReal) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 8 := exp_neg_three_le
  have hcount : ∀ ω, (m : ℝ) - (G ω).card ≤ ∑ j, Z j ω := by
    intro ω
    have h1 : ∑ j, Z j ω = ∑ ℓ : Fin m, ∑ c : Fin 2, g ((Y ω ∩ C ℓ c).encard) := by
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
  set X' : Fin (m * 2) → Ω → ℝ := fun j ω => Z j ω - ∫ ω', Z j ω' ∂P with hX'
  have hindX' : iIndepFun X' P :=
    hind.comp (fun j k => g k - ∫ ω', Z j ω' ∂P) (fun j => Measurable.of_discrete)
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (m * 2))),
      HasSubgaussianMGF (X' j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ =>
    hasSubgaussianMGF_of_mem_Icc (hZm j).aemeasurable
      (ae_of_all _ fun ω => ⟨(hg01 _).1, (hg01 _).2⟩)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindX' hsub (ε := (m : ℝ) / 4) (by positivity)
  have hsubset : {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ⊆ {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_le] at hω ⊢
    have h1 := hcount ω
    have h2 : ∑ j, X' j ω = ∑ j, Z j ω - ∑ j, ∫ ω', Z j ω' ∂P := Finset.sum_sub_distrib _ _
    have h3 : ∑ j : Fin (m * 2), ∫ ω', Z j ω' ∂P ≤ ∑ j : Fin (m * 2), (1 / 8 : ℝ) :=
      Finset.sum_le_sum fun j _ => hEZ j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [h2]
    linarith
  have hexp : -((m : ℝ) / 4) ^ 2 / (2 * ∑ j ∈ (Finset.univ : Finset (Fin (m * 2))),
      (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -((m : ℝ) / 16) := by
    simp only [sub_zero, nnnorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rcases eq_or_ne (m : ℝ) 0 with hm | hm
    · rw [hm]; ring
    · field_simp
      ring
  calc P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ P {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := measure_mono hsubset
    _ = ENNReal.ofReal (P.real {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 16))) := by
      refine ENNReal.ofReal_le_ofReal (hH.trans_eq ?_)
      rw [← hexp]
      push_cast
      rfl

/-! ### The counting step -/

/-- **The counting step of Lemma 7.7** (repaired as for Lemma 7.4): for each
`(q', x₀, a, b) ∈ 𝒟 × ℚ² × ℚ × ℚ` with `x₀ + D^{q'}_-[a, b] ⊆ {f > f(x₀)/2}`,
`P(4 #good < m_n) ≤ exp(-m_n/16) ≤ e^{1/8} exp(-(√(ab)/(16 L)) √n)`, which is summable in `n`; the Borel-Cantelli
lemma over this countable family gives one event of probability one. -/
theorem lemma77CellCountStep_holds : Lemma77CellCountStep.{u} := by
  intro 𝒟 h𝒟c h𝒟0 U f hU hUb hf Ω _ P _ X hX
  classical
  haveI : Countable 𝒟 := h𝒟c.to_subtype
  let cond : Plane → Plane → ℚ → ℚ → Prop := fun q x₀ a b =>
    0 < a ∧ 0 < b ∧ x₀ +ᵥ lowerRect q a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x}
  let bad : Plane → Plane → ℚ → ℚ → ℕ → Set Ω := fun q x₀ a b n => {ω | cond q x₀ a b ∧
    ¬ ((specialGrowthDepth a b (f x₀) n : ℝ) ≤
      4 * ((specialGrowthGoodLevels (X n ω) q x₀ (specialGrowthStepS a b (f x₀) n)
        (specialGrowthStepT a b (f x₀) n) (specialGrowthDepth a b (f x₀) n)).card : ℝ))}
  let E : 𝒟 × ℚ × ℚ × ℚ × ℚ → ℕ → Set Ω := fun i n =>
    bad i.1 (pt i.2.1 i.2.2.1) i.2.2.2.1 i.2.2.2.2 n
  have hsum : ∀ i, ∑' n, P (E i n) ≠ ∞ := by
    rintro ⟨⟨q, hq𝒟⟩, r₁, r₂, a, b⟩
    have hq0 : q ≠ 0 := h𝒟0 q hq𝒟
    set x₀ : Plane := pt r₁ r₂
    by_cases hc : cond q x₀ a b
    · obtain ⟨ha, hb, hbox⟩ := hc
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have hfx₀ : 0 < f x₀ := by
        have := (hbox (self_mem_vadd_lowerRect q x₀ ha'.le hb'.le)).2
        linarith
      set L := specialGrowthScale (f x₀) with hLdef
      have hL : 0 < L := specialGrowthScale_pos hfx₀
      set ε := Real.sqrt ((a : ℝ) * b) / (16 * L) with hε
      have hεpos : 0 < ε := div_pos (Real.sqrt_pos.2 (mul_pos ha' hb')) (by positivity)
      set bn : ℕ → ℝ := fun n => Real.exp (1 / 8) * Real.exp (-(ε * Real.sqrt n)) with hbn
      have hbsum : Summable bn := by
        refine Summable.mul_left _ ((summable_nat_add_iff 1).1 ?_)
        refine (summable_exp_neg_mul_sqrt hεpos one_pos).congr fun n => ?_
        simp only [one_mul, Nat.cast_add, Nat.cast_one]
      have hbound : ∀ n, P (E (⟨q, hq𝒟⟩, r₁, r₂, a, b) n) ≤ ENNReal.ofReal (bn n) := by
        intro n
        set m := specialGrowthDepth a b (f x₀) n with hmdef
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · have : E (⟨q, hq𝒟⟩, r₁, r₂, a, b) n = ∅ := by
            ext ω
            simp only [E, bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
            intro _
            rw [← hmdef, hm0, Nat.cast_zero]
            positivity
          rw [this, measure_empty]
          exact zero_le
        · have hn : 0 < n := by
            rcases Nat.eq_zero_or_pos n with hn0 | hn0
            · exfalso
              rw [hmdef, hn0] at hm1
              simp [specialGrowthDepth, specialGrowthSide] at hm1
            · exact hn0
          have hx1 : 1 ≤ Real.sqrt ((a : ℝ) * b) / specialGrowthSide (f x₀) n := by
            have h2 : 0 < ⌊Real.sqrt ((a : ℝ) * b) / specialGrowthSide (f x₀) n⌋₊ := by
              rw [hmdef, specialGrowthDepth] at hm1
              omega
            exact Nat.floor_pos.1 h2
          obtain ⟨hα, hβ, hTa, hSb, hm2, -⟩ := specialGrowth_arith ha' hb' hfx₀ hn hx1
          have hxeq : Real.sqrt ((a : ℝ) * b) / specialGrowthSide (f x₀) n =
              Real.sqrt ((a : ℝ) * b) / L * Real.sqrt n := by
            rw [specialGrowthSide, ← hLdef, div_div_eq_mul_div]
            ring
          set α := specialGrowthStepS a b (f x₀) n with hαdef
          set β := specialGrowthStepT a b (f x₀) n with hβdef
          have hsubE : E (⟨q, hq𝒟⟩, r₁, r₂, a, b) n ⊆ {ω | ¬ ((m : ℝ) ≤
              4 * ((specialGrowthGoodLevels (X n ω) q x₀ α β m).card : ℝ))} := fun ω hω => hω.2
          have htail := measure_lt_card_specialGoodLevels_le (hX n) m (specialGrowthCell q x₀ α β)
            (fun ℓ c => (isClosed_specialGrowthCell q x₀ α β ℓ c).measurableSet)
            (fun ℓ c => hf.poissonIntensity_lt_top hUb n _)
            (fun ℓ hℓ c => ofReal_three_le_poissonIntensity_specialGrowthCell hq0 ha' hb' hn hfx₀ hbox c hα
              (specialGrowthCell_subset_lowerRect hα hβ hℓ hTa hSb c))
            (fun ℓ ℓ' c c' hne => specialGrowthCell_disjoint hα hβ hne)
            (fun ω => specialGrowthGoodLevels (X n ω) q x₀ α β m)
            (fun ω ℓ hℓ hgood => by
              simp only [specialGrowthGoodLevels, Finset.mem_filter, Finset.mem_range]
              exact ⟨hℓ, hgood⟩)
          refine (measure_mono hsubE).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
          show _ ≤ Real.exp (1 / 8) * Real.exp (-(ε * Real.sqrt n))
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : ε * Real.sqrt n = Real.sqrt ((a : ℝ) * b) / L * Real.sqrt n / 16 := by rw [hε]; ring
          rw [this]
          rw [hxeq] at hm2
          linarith
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hbsum]
      exact ENNReal.ofReal_ne_top
    · have : ∀ n, E (⟨q, hq𝒟⟩, r₁, r₂, a, b) n = ∅ := fun n => by
        ext ω
        simp only [E, bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hc
      simp [this]
  filter_upwards [ae_forall_eventually_not_mem hsum] with ω hω
  intro q hq𝒟 x₀ hx₀ a b ha hb hbox
  obtain ⟨r₁, r₂, rfl⟩ := hx₀
  filter_upwards [hω (⟨q, hq𝒟⟩, r₁, r₂, a, b)] with n hn
  by_contra hcon
  exact hn ⟨⟨ha, hb, hbox⟩, hcon⟩

/-! ### Lemma 7.7 -/

/-- **Lemma 7.7 with a monotone `ρ`** (`Lemma77MonotoneStmt`), with `ρ(t) = 1/(8 √2 √(24/t))`, from Theorem 2.1
(Durier-Michelot) and Proposition 2.1 (the dynamic programming principle). -/
theorem lemma77Monotone : Lemma77MonotoneStmt.{u} :=
  lemma77_of_steps thm21 (prop21_of_thm21 thm21) lemma77CellCountStep_holds

/-- **Lemma 7.7** (`lemma:special-planar-growth`). The strong law of
large numbers of the proof (via Lemma 7.5) is replaced by Hoeffding's inequality and the Borel-Cantelli
lemma (valid for every coupling of the `X_{nf}`). -/
theorem lemma77 : Lemma77SpecialPlanarGrowthStmt.{u} :=
  lemma77_of_monotone lemma77Monotone

end ParetoPeeling
