import ParetoPeeling.Steps.Sec7.Lemma74
import ParetoPeeling.Steps.Sec7.Prop72
import ParetoPeeling.Statements.Section2
import ParetoPeeling.Infra.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian

/-! # Proof of Lemma 7.4 (box growth)

Proofs of the steps stated in `ParetoPeeling.Steps.Sec7.Lemma74`:
* `lemma74ConePeelStep_of_lemma62`: the height-value form of Lemma 6.2 (ii), from Lemma 6.2 applied to
  `A ∩ int(E_k(A))`;
* `lemma74ConeMonotoneStep_of_lemma62_thm21`: its form for arbitrary points, from Lemma 6.2 (ii) applied to the
  four points themselves and Theorem 2.1 (both directions) for that four-point set and for `A ∩ int(E_{k-1}(A))`;
* `lemma74CellCountStep_holds`: the counting step (Hoeffding's inequality and the Borel-Cantelli lemma);
* `lemma74`: Lemma 7.4 from Lemma 6.2 and Theorem 2.1.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal NNReal

universe u

namespace ParetoPeeling

/-! ### The deterministic steps -/

/-- `u_A(y) ≥ k` iff `y ∈ int(E_k(A))`, for every `k ∈ ℕ` (`E_0 = ℝ²`). -/
lemma mem_interior_peel_of_le_height {φ : PlanarNorm} {A : Set Plane} {y : Plane} {k : ℕ}
    (hy : (k : ℕ∞) ≤ height φ A y) : y ∈ interior (peel φ A k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [peel]
  · exact (mem_interior_peel_iff_le_height A y hk).2 hy

/-- The minimum of the heights of four points of a finite set is a natural number. -/
lemma exists_natCast_eq_min_height {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite) (y₁ y₂ y₃ y₄ : Plane) :
    ∃ k : ℕ, (k : ℕ∞) =
      min (min (height φ A y₁) (height φ A y₂)) (min (height φ A y₃) (height φ A y₄)) :=
  ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (height_ne_top hA y₁)
    ((min_le_left _ _).trans (min_le_left _ _)))

/-- **Height-value form of Lemma 6.2 (ii)**: from Lemma 6.2 (ii) applied to the finite set
`A ∩ int(E_k(A))`, `k = min u_A(y)`, which contains the four points. -/
theorem lemma74ConePeelStep_of_lemma62 (h62 : Lemma62ConeReductionStmt) : Lemma74ConePeelStep := by
  intro φ A hA p hp x y₁p y₁m y₂p y₂m h1p h1m h2p h2m hA1p hA1m hA2p hA2m
  obtain ⟨k, hk⟩ := exists_natCast_eq_min_height (φ := φ) hA y₁p y₁m y₂p y₂m
  rw [← hk]
  have hfin : (A ∩ interior (peel φ A k)).Finite := hA.subset Set.inter_subset_left
  have hx := (h62 φ _ hfin).2 x p hp ⟨y₁p, y₁m, y₂p, y₂m,
    ⟨h1p, hA1p, mem_interior_peel_of_le_height (hk ▸ (min_le_left _ _).trans (min_le_left _ _))⟩,
    ⟨h1m, hA1m, mem_interior_peel_of_le_height (hk ▸ (min_le_left _ _).trans (min_le_right _ _))⟩,
    ⟨h2p, hA2p, mem_interior_peel_of_le_height (hk ▸ (min_le_right _ _).trans (min_le_left _ _))⟩,
    ⟨h2m, hA2m, mem_interior_peel_of_le_height (hk ▸ (min_le_right _ _).trans (min_le_right _ _))⟩⟩
  rw [← peel_succ, mem_interior_peel_iff_le_height A x (Nat.le_add_left 1 k)] at hx
  exact_mod_cast hx

/-- If `S + S ⊆ S`, then `y ∈ x + int(S)` and `a ∈ y + int(S)` give `a ∈ x + int(S)`. -/
lemma mem_vadd_interior_trans {S : Set Plane} (hS : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) {x y a : Plane}
    (hy : y ∈ x +ᵥ interior S) (ha : a ∈ y +ᵥ interior S) : a ∈ x +ᵥ interior S := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hy ha ⊢
  set s := -x + y
  have hT : (fun v => -s + v) ⁻¹' interior S ⊆ interior S := by
    refine interior_maximal (fun v hv => ?_) (isOpen_interior.preimage (continuous_const.add continuous_id))
    have := hS s (interior_subset hy) _ (interior_subset hv)
    simpa using this
  have he : -x + a = s + (-y + a) := by simp only [s]; abel
  rw [he]
  exact hT (by simpa using ha)

/-- The flat cone `Q_p` is closed under addition. -/
lemma PlanarNorm.add_mem_flatCone {φ : PlanarNorm} {p u v : Plane} (hu : u ∈ φ.flatCone p)
    (hv : v ∈ φ.flatCone p) : u + v ∈ φ.flatCone p := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  obtain ⟨c, d, hc, hd, rfl⟩ := hv
  exact ⟨a + c, b + d, by positivity, by positivity, by rw [add_smul, add_smul]; abel⟩

/-- The half-plane `H_q` is closed under addition. -/
lemma add_mem_halfspace {q u v : Plane} (hu : u ∈ halfspace q) (hv : v ∈ halfspace q) :
    u + v ∈ halfspace q := by
  simp only [halfspace, Set.mem_setOf_eq, inner_add_right] at hu hv ⊢
  linarith

/-- **Monotonicity of the height function along the four cones** (the base of the induction of Step 2):
if `y₁^± ∈ x ± int(Q_p)` and `y₂^± ∈ x ± int(𝒬_p)` all have `u_A ≥ k ≥ 1`, they lie in
`int(𝒫(A'))`, `A' = A ∩ int(E_{k-1}(A))`. Theorem 2.1 for `A'` gives points of `A'` in `y + int(Q_{p'})` and
`y + int(H_{q^⊥})`; Lemma 6.2 (ii) and Theorem 2.1 for the four-point set `{y₁^±, y₂^±}` give, for each `p' ∈ 𝒩*`
and `q ∈ ℰ`, one of the four points in `x + int(Q_{p'})`, resp. `x + int(H_{q^⊥})`; so `A'` meets
`x + int(Q_{p'})` and `x + int(H_{q^⊥})`, and Theorem 2.1 for `A'` gives `x ∈ int(E_k(A))`. -/
theorem lemma74ConeMonotoneStep_of_lemma62_thm21 (h62 : Lemma62ConeReductionStmt)
    (hdur : Thm21DurierStmt) : Lemma74ConeMonotoneStep := by
  intro φ A hA p hp x y₁p y₁m y₂p y₂m h1p h1m h2p h2m
  obtain ⟨k, hk⟩ := exists_natCast_eq_min_height (φ := φ) hA y₁p y₁m y₂p y₂m
  rw [← hk]
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · rw [hk0, Nat.cast_zero]; exact zero_le
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set A' := A ∩ interior (peel φ A j) with hA'def
  have hA'c : IsCompact A' := (hA.subset Set.inter_subset_left).isCompact
  have hy : ∀ y, ((j + 1 : ℕ) : ℕ∞) ≤ height φ A y → y ∈ interior (paretoHull φ A') := fun y hyk =>
    mem_interior_peel_of_le_height hyk
  set B : Set Plane := {y₁p, y₁m, y₂p, y₂m} with hBdef
  have hB : B.Finite := by simp [hBdef]
  have hxB := (h62 φ B hB).2 x p hp ⟨y₁p, y₁m, y₂p, y₂m, ⟨h1p, by simp [hBdef]⟩, ⟨h1m, by simp [hBdef]⟩,
    ⟨h2p, by simp [hBdef]⟩, ⟨h2m, by simp [hBdef]⟩⟩
  obtain ⟨hBflat, hBhalf⟩ := ((hdur φ B hB.isCompact).1 x).1 hxB
  have hyB : ∀ y ∈ B, y ∈ interior (paretoHull φ A') := by
    intro y hyB'
    simp only [hBdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hyB'
    rcases hyB' with rfl | rfl | rfl | rfl
    · exact hy _ (hk ▸ (min_le_left _ _).trans (min_le_left _ _))
    · exact hy _ (hk ▸ (min_le_left _ _).trans (min_le_right _ _))
    · exact hy _ (hk ▸ (min_le_right _ _).trans (min_le_left _ _))
    · exact hy _ (hk ▸ (min_le_right _ _).trans (min_le_right _ _))
  have hxA' : x ∈ interior (paretoHull φ A') := by
    refine ((hdur φ A' hA'c).1 x).2 ⟨fun p' hp' => ?_, fun q hq => ?_⟩
    · obtain ⟨y, hyB', hyx⟩ := Set.nonempty_iff_ne_empty.2 (hBflat p' hp')
      obtain ⟨a', ha'A, ha'y⟩ :=
        Set.nonempty_iff_ne_empty.2 ((((hdur φ A' hA'c).1 y).1 (hyB y hyB')).1 p' hp')
      exact Set.nonempty_iff_ne_empty.1
        ⟨a', ha'A, mem_vadd_interior_trans (fun u hu v hv => PlanarNorm.add_mem_flatCone hu hv) hyx ha'y⟩
    · obtain ⟨y, hyB', hyx⟩ := Set.nonempty_iff_ne_empty.2 (hBhalf q hq)
      obtain ⟨a', ha'A, ha'y⟩ :=
        Set.nonempty_iff_ne_empty.2 ((((hdur φ A' hA'c).1 y).1 (hyB y hyB')).2 q hq)
      exact Set.nonempty_iff_ne_empty.1
        ⟨a', ha'A, mem_vadd_interior_trans (fun u hu v hv => add_mem_halfspace hu hv) hyx ha'y⟩
  rw [hA'def, ← peel_succ, mem_interior_peel_iff_le_height A x (Nat.le_add_left 1 j)] at hxA'
  exact hxA'

/-! ### The counting step -/

/-- `e^{-3} ≤ 1/8`. -/
lemma exp_neg_three_le : Real.exp (-3) ≤ 1 / 8 := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    rw [h3]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h8

/-- **Hoeffding bound for the good levels** (used in place of the
strong law of large numbers): let `Y` be a Poisson point process with
mean measure `μ`, and `C ℓ c` (`ℓ < m`, `c : Fin 4`) pairwise disjoint measurable cells of finite mean measure
`≥ 3`. If `G ω` contains every level `ℓ < m` whose four cells meet `Y ω`, then
`P(4 #G < m) ≤ exp(-m/32)`. The `4m` indicators of empty cells are independent with mean `e^{-μ(C)} ≤ 1/8`; at most
`Z` levels are bad, `Z` their sum, and Hoeffding's inequality gives `P(Z - E Z ≥ m/4) ≤ exp(-(m/4)²/(2m))`. -/
theorem measure_lt_card_goodLevels_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set Plane} {μ : Measure Plane} (hY : IsPoissonPointProcess P Y μ) (m : ℕ)
    (C : ℕ → Fin 4 → Set Plane) (hCm : ∀ ℓ c, MeasurableSet (C ℓ c)) (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hC3 : ∀ ℓ < m, ∀ c, ENNReal.ofReal 3 ≤ μ (C ℓ c))
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (G : Ω → Finset ℕ) (hG : ∀ ω, ∀ ℓ < m, (∀ c, (Y ω ∩ C ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 32))) := by
  classical
  set e : Fin m × Fin 4 ≃ Fin (m * 4) := finProdFinEquiv with he
  set B : Fin (m * 4) → Set Plane := fun j => C (e.symm j).1 (e.symm j).2 with hB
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
  have hind := hY.iIndepFun_encard_inter (m * 4) B hBm hBfin hBdisj
  set N : Fin (m * 4) → Ω → ℕ∞ := fun j ω => (Y ω ∩ B j).encard with hN
  have hNm : ∀ j, Measurable (N j) := fun j => hY.measurable_encard_inter _ (hBm j) (hBfin j)
  set g : ℕ∞ → ℝ := fun k => if k = 0 then 1 else 0 with hg
  have hg01 : ∀ k, 0 ≤ g k ∧ g k ≤ 1 := fun k => by simp only [hg]; split_ifs <;> norm_num
  set Z : Fin (m * 4) → Ω → ℝ := fun j ω => g (N j ω) with hZ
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
    have h1 : ∑ j, Z j ω = ∑ ℓ : Fin m, ∑ c : Fin 4, g ((Y ω ∩ C ℓ c).encard) := by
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
  set X' : Fin (m * 4) → Ω → ℝ := fun j ω => Z j ω - ∫ ω', Z j ω' ∂P with hX'
  have hindX' : iIndepFun X' P :=
    hind.comp (fun j k => g k - ∫ ω', Z j ω' ∂P) (fun j => Measurable.of_discrete)
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (m * 4))),
      HasSubgaussianMGF (X' j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ =>
    hasSubgaussianMGF_of_mem_Icc (hZm j).aemeasurable
      (ae_of_all _ fun ω => ⟨(hg01 _).1, (hg01 _).2⟩)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindX' hsub (ε := (m : ℝ) / 4) (by positivity)
  have hsubset : {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ⊆ {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_le] at hω ⊢
    have h1 := hcount ω
    have h2 : ∑ j, X' j ω = ∑ j, Z j ω - ∑ j, ∫ ω', Z j ω' ∂P := Finset.sum_sub_distrib _ _
    have h3 : ∑ j : Fin (m * 4), ∫ ω', Z j ω' ∂P ≤ ∑ j : Fin (m * 4), (1 / 8 : ℝ) :=
      Finset.sum_le_sum fun j _ => hEZ j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    rw [h2]
    linarith
  have hexp : -((m : ℝ) / 4) ^ 2 / (2 * ∑ j ∈ (Finset.univ : Finset (Fin (m * 4))),
      (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -((m : ℝ) / 32) := by
    simp only [sub_zero, nnnorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rcases eq_or_ne (m : ℝ) 0 with hm | hm
    · rw [hm]; ring
    · field_simp
      ring
  calc P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ P {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω} := measure_mono hsubset
    _ = ENNReal.ofReal (P.real {ω | (m : ℝ) / 4 ≤ ∑ j, X' j ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 32))) := by
      refine ENNReal.ofReal_le_ofReal (hH.trans_eq ?_)
      rw [← hexp]
      push_cast
      rfl

/-! ### The cells of the box `x₀ + [-a, a]²` -/

/-- The corner cells of the levels `ℓ < m` lie in `x₀ + [-a, a]²` when `(m+1) h ≤ a`. -/
lemma boxGrowthCell_subset {x₀ : Plane} {h a : ℝ} (hh : 0 < h) {m ℓ : ℕ} (hℓ : ℓ < m)
    (hma : ((m : ℝ) + 1) * h ≤ a) (c : Fin 4) :
    boxGrowthCell x₀ h ℓ c ⊆ x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) := by
  intro z hz
  have hℓ' : (ℓ : ℝ) + 1 ≤ m := by exact_mod_cast hℓ
  have hmul := mul_le_mul_of_nonneg_right hℓ' hh.le
  have hb : ∀ i, |z i - x₀ i| ≤ a := by
    intro i
    obtain ⟨h1, h2⟩ := mem_boxGrowthCell hz i
    have e : |z i - x₀ i| = |cornerSign c i * (z i - x₀ i)| := by rw [abs_mul, abs_cornerSign, one_mul]
    rw [e, abs_le]
    have : (0 : ℝ) ≤ (ℓ + 1) * h := by positivity
    constructor <;> nlinarith
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have h0 := abs_le.1 (hb 0)
  have h1 := abs_le.1 (hb 1)
  simp only [rect, Set.mem_setOf_eq, PiLp.add_apply, PiLp.neg_apply, pt_zero, pt_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- Distinct corner cells are disjoint (different quadrants, or different levels in one quadrant). -/
lemma boxGrowthCell_disjoint {x₀ : Plane} {h : ℝ} (hh : 0 < h) {ℓ ℓ' : ℕ} {c c' : Fin 4}
    (hne : (ℓ, c) ≠ (ℓ', c')) : Disjoint (boxGrowthCell x₀ h ℓ c) (boxGrowthCell x₀ h ℓ' c') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have a0 := mem_boxGrowthCell hz 0
  have a1 := mem_boxGrowthCell hz 1
  have b0 := mem_boxGrowthCell hz' 0
  have b1 := mem_boxGrowthCell hz' 1
  have hl : (0 : ℝ) < (ℓ + 1) * h := by positivity
  have hl' : (0 : ℝ) < (ℓ' + 1) * h := by positivity
  by_cases hcc : c = c'
  · subst hcc
    have hℓ : ℓ ≠ ℓ' := fun h' => hne (by rw [h'])
    rcases Nat.lt_or_gt_of_ne hℓ with hlt | hlt
    · have : (ℓ : ℝ) + 1 ≤ ℓ' := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hh.le
      linarith [a0.2, b0.1]
    · have : (ℓ' : ℝ) + 1 ≤ ℓ := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hh.le
      linarith [a0.1, b0.2]
  · fin_cases c <;> fin_cases c' <;> simp at hcc <;> norm_num [cornerSign] at a0 a1 b0 b1 <;> linarith

/-- The mean of a corner cell is at least `3`: on `x₀ + [-a, a]² ⊆ {f > f(x₀)/2}` the intensity is
`n f ≥ n f(x₀)/2`, and the cell has area `(h_n/2)² = L(f(x₀))²/(4n) = 6/(n f(x₀))`. -/
lemma ofReal_three_le_poissonIntensity_boxGrowthCell {U : Set Plane} {f : Plane → ℝ} {x₀ : Plane} {a : ℝ}
    {n : ℕ} (hn : 0 < n) (hfx₀ : 0 < f x₀)
    (hbox : x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x})
    {m ℓ : ℕ} (hℓ : ℓ < m) (hma : ((m : ℝ) + 1) * boxGrowthSide (f x₀) n ≤ a) (c : Fin 4) :
    ENNReal.ofReal 3 ≤
      poissonIntensity U (fun x => (n : ℝ) * f x) (boxGrowthCell x₀ (boxGrowthSide (f x₀) n) ℓ c) := by
  set h := boxGrowthSide (f x₀) n with hhdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hL : 0 < boxGrowthScale (f x₀) := Real.sqrt_pos.2 (by positivity)
  have hh : 0 < h := div_pos hL hsq
  have hBm : MeasurableSet (boxGrowthCell x₀ h ℓ c) := measurableSet_vadd_rect _ _ _
  have hBsub := boxGrowthCell_subset (x₀ := x₀) hh hℓ hma c
  have hBU : boxGrowthCell x₀ h ℓ c ∩ U = boxGrowthCell x₀ h ℓ c :=
    Set.inter_eq_left.2 fun z hz => (hbox (hBsub hz)).1
  rw [poissonIntensity_apply _ _ hBm, hBU]
  have hvol : volume (boxGrowthCell x₀ h ℓ c) = ENNReal.ofReal ((2 * (h / 4)) ^ 2) :=
    volume_vadd_rect_centered _ (by positivity)
  have hL2 : boxGrowthScale (f x₀) ^ 2 = 24 / f x₀ := Real.sq_sqrt (by positivity)
  have hn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  have hh2 : h ^ 2 = 24 / f x₀ / n := by rw [hhdef, boxGrowthSide, div_pow, hL2, hn2]
  calc ENNReal.ofReal 3 = ENNReal.ofReal ((n : ℝ) * (f x₀ / 2)) * volume (boxGrowthCell x₀ h ℓ c) := by
        rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (n : ℝ) * (f x₀ / 2) * (2 * (h / 4)) ^ 2 = n * f x₀ * h ^ 2 / 8 := by ring
        rw [this, hh2]
        field_simp
        norm_num
    _ = ∫⁻ _ in boxGrowthCell x₀ h ℓ c, ENNReal.ofReal ((n : ℝ) * (f x₀ / 2)) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in boxGrowthCell x₀ h ℓ c, ENNReal.ofReal ((n : ℝ) * f x) :=
        setLIntegral_mono' hBm fun x hx => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hbox (hBsub hx)).2.le hn'.le)

/-- **The counting step of Lemma 7.4** (Step 1, repaired): for each rational `(x₀, a)` with
`x₀ + [-a, a]² ⊆ {f > f(x₀)/2}`, `P(4 #good < m_n) ≤ exp(-m_n/32) ≤ e^{1/16} exp(-(a/(32 L)) √n)`, which is
summable in `n`; the Borel-Cantelli lemma over the countable family of `(x₀, a)` gives one event of probability one
(Step 3, with the event indexed by `(x₀, a)`). -/
theorem lemma74CellCountStep_holds : Lemma74CellCountStep.{u} := by
  intro U f hU hUb hf Ω _ P _ X hX
  classical
  let cond : Plane → ℚ → Prop := fun x₀ a =>
    0 < a ∧ x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x}
  let bad : Plane → ℚ → ℕ → Set Ω := fun x₀ a n => {ω | cond x₀ a ∧
    ¬ ((boxGrowthDepth a (f x₀) n : ℝ) ≤
      4 * ((boxGrowthGoodLevels (X n ω) x₀ (boxGrowthSide (f x₀) n) (boxGrowthDepth a (f x₀) n)).card : ℝ))}
  let E : ℚ × ℚ × ℚ → ℕ → Set Ω := fun i n => bad (pt i.1 i.2.1) i.2.2 n
  have hsum : ∀ i, ∑' n, P (E i n) ≠ ∞ := by
    rintro ⟨r₁, r₂, a⟩
    set x₀ : Plane := pt r₁ r₂
    by_cases hc : cond x₀ a
    · obtain ⟨ha, hbox⟩ := hc
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hx₀box : x₀ ∈ x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) := by
        refine ⟨0, ?_, by simp⟩
        simp only [rect, Set.mem_setOf_eq, PiLp.zero_apply, pt_zero, pt_one]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      have hfx₀ : 0 < f x₀ := by have := (hbox hx₀box).2; linarith
      set L := boxGrowthScale (f x₀) with hLdef
      have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
      set ε := (a : ℝ) / (32 * L) with hε
      have hεpos : 0 < ε := by positivity
      set b : ℕ → ℝ := fun n => Real.exp (1 / 16) * Real.exp (-(ε * Real.sqrt n)) with hb
      have hbsum : Summable b := by
        refine Summable.mul_left _ ((summable_nat_add_iff 1).1 ?_)
        refine (summable_exp_neg_mul_sqrt hεpos one_pos).congr fun n => ?_
        simp only [one_mul, Nat.cast_add, Nat.cast_one]
      have hbound : ∀ n, P (E (r₁, r₂, a) n) ≤ ENNReal.ofReal (b n) := by
        intro n
        set m := boxGrowthDepth a (f x₀) n with hmdef
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · have : E (r₁, r₂, a) n = ∅ := by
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
              simp [boxGrowthDepth, boxGrowthSide] at hm1
            · exact hn0
          set h := boxGrowthSide (f x₀) n with hhdef
          have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
          have hh : 0 < h := div_pos hL hsq
          have hah : (a : ℝ) / h = (a / L) * Real.sqrt n := by
            rw [hhdef, boxGrowthSide, ← hLdef]
            field_simp
          have hfl : ⌊(a : ℝ) / h⌋₊ ≤ m + 1 := by rw [hmdef, boxGrowthDepth, ← hhdef]; exact le_tsub_add
          have hfl1 : 1 ≤ ⌊(a : ℝ) / h⌋₊ := by rw [hmdef, boxGrowthDepth, ← hhdef] at hm1; omega
          have hmcast : (m : ℝ) + 1 = ⌊(a : ℝ) / h⌋₊ := by
            rw [hmdef, boxGrowthDepth, ← hhdef, Nat.cast_sub hfl1, Nat.cast_one, sub_add_cancel]
          have hma : ((m : ℝ) + 1) * h ≤ a := by
            rw [hmcast]
            calc (⌊(a : ℝ) / h⌋₊ : ℝ) * h ≤ (a / h) * h :=
                  mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
              _ = a := div_mul_cancel₀ _ hh.ne'
          have hm2 : (a / L) * Real.sqrt n - 2 ≤ m := by
            have := Nat.lt_floor_add_one ((a : ℝ) / h)
            rw [← hmcast, hah] at this
            linarith
          have hsubE : E (r₁, r₂, a) n ⊆ {ω | ¬ ((m : ℝ) ≤
              4 * ((boxGrowthGoodLevels (X n ω) x₀ h m).card : ℝ))} := fun ω hω => hω.2
          have htail := measure_lt_card_goodLevels_le (hX n) m (boxGrowthCell x₀ h)
            (fun ℓ c => measurableSet_vadd_rect _ _ _) (fun ℓ c => hf.poissonIntensity_lt_top hUb n _)
            (fun ℓ hℓ c => ofReal_three_le_poissonIntensity_boxGrowthCell hn hfx₀ hbox hℓ hma c)
            (fun ℓ ℓ' c c' hne => boxGrowthCell_disjoint hh hne)
            (fun ω => boxGrowthGoodLevels (X n ω) x₀ h m)
            (fun ω ℓ hℓ hgood => by
              simp only [boxGrowthGoodLevels, Finset.mem_filter, Finset.mem_range]
              exact ⟨hℓ, hgood⟩)
          refine (measure_mono hsubE).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
          show _ ≤ Real.exp (1 / 16) * Real.exp (-(ε * Real.sqrt n))
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : ε * Real.sqrt n = (a / L) * Real.sqrt n / 32 := by rw [hε]; field_simp
          rw [this]
          linarith
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hbsum]
      exact ENNReal.ofReal_ne_top
    · have : ∀ n, E (r₁, r₂, a) n = ∅ := fun n => by
        ext ω
        simp only [E, bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hc
      simp [this]
  filter_upwards [ae_forall_eventually_not_mem hsum] with ω hω
  intro x₀ hx₀ a ha hbox
  obtain ⟨r₁, r₂, rfl⟩ := hx₀
  filter_upwards [hω (r₁, r₂, a)] with n hn
  by_contra hcon
  exact hn ⟨⟨ha, hbox⟩, hcon⟩

/-- **Lemma 7.4** (`lemma:box-growth`), from Lemma 6.2
(`lemma:cone-reduction`) and Theorem 2.1 (Durier-Michelot), with `ρ(t) = 1/(8 √(24/t))`. The strong law of large
numbers is replaced by Hoeffding's inequality and the Borel-Cantelli lemma (valid for every coupling of
the `X_{nf}`), and the a.s. event is indexed by `(x₀, a) ∈ ℚ² × ℚ`. -/
theorem lemma74 (h62 : Lemma62ConeReductionStmt) (hdur : Thm21DurierStmt) : Lemma74BoxGrowthStmt.{u} :=
  lemma74_of_steps (lemma74ConeMonotoneStep_of_lemma62_thm21 h62 hdur) (lemma74ConePeelStep_of_lemma62 h62)
    lemma74CellCountStep_holds

end ParetoPeeling
