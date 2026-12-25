import ParetoPeeling.Steps.Sec7.Lemma75
import ParetoPeeling.Steps.Sec7.Lemma71
import ParetoPeeling.Proofs.Sec7.BoxGrowth
import ParetoPeeling.Proofs.Sec4.LInfEstimate

/-! # Proof of Lemma 7.5 (unidirectional growth)

Proofs of the steps stated in `ParetoPeeling.Steps.Sec7.Lemma75`:
* `lemma75ConeLayerStep_of_lemma62_thm21`: the height-value form of Lemma 6.2 (ii) with points of `A` of height
  `≥ k` and arbitrary points of height `≥ k + 1`, from Lemma 6.2 (ii) for the four-point set and Theorem 2.1 (both
  directions) for that set and for `A ∩ int(E_k(A))`;
* `lemma75CellCountStep_holds`: the counting step in a frame (Hoeffding's inequality for the `2m` independent cells,
  `measure_lt_card_goodLevels_two_le`, and the Borel-Cantelli lemma over `(x₀, a, b) ∈ ℚ² × ℚ × ℚ`). The cells are
  images of rectangles under the linear map `z ↦ z₁ e₁ + z₂ e₂` (`qLinearEquiv`), of area `|det| h₁ h₂/4`;
* `lemma75`: Lemma 7.5 from Lemma 6.2 and Theorem 2.1; `frameGrowth`: its form in any peeling frame;
* `lemma71`: Lemma 7.1 from Lemma 6.2 and Theorem 2.1 (`ParetoPeeling.Steps.Sec7.Lemma71`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal NNReal

universe u

namespace ParetoPeeling

/-! ### The deterministic step -/

/-- **The layer step** ("by dynamic programming"): if the four points `y₁^± ∈ x ± int(Q_p)`,
`y₂^± ∈ x ± int(𝒬_p)` are ready at level `k`, each lies in `A' = A ∩ int(E_k(A))` or in `int(𝒫(A'))`. Lemma 6.2 (ii)
and Theorem 2.1 for the four-point set give, for each `p' ∈ 𝒩*` and `q ∈ ℰ`, one of the four points in
`x + int(Q_{p'})`, resp. `x + int(H_{q^⊥})`; a point of `A'` there is a witness, and a point of `int(𝒫(A'))` has one in
its own cone by Theorem 2.1 for `A'`, which lies in the cone at `x`. Theorem 2.1 for `A'` gives
`x ∈ int(𝒫(A')) = int(E_{k+1}(A))`. -/
theorem lemma75ConeLayerStep_of_lemma62_thm21 (h62 : Lemma62ConeReductionStmt) (hdur : Thm21DurierStmt) :
    Lemma75ConeLayerStep := by
  intro φ A hA p hp k x y₁p y₁m y₂p y₂m h1p h1m h2p h2m r1p r1m r2p r2m
  set A' := A ∩ interior (peel φ A k) with hA'def
  have hA'c : IsCompact A' := (hA.subset Set.inter_subset_left).isCompact
  have hready : ∀ y, PeelReady φ A k y → y ∈ A' ∨ y ∈ interior (paretoHull φ A') := by
    rintro y (⟨hyA, hyk⟩ | hyk)
    · exact Or.inl ⟨hyA, mem_interior_peel_of_le_height hyk⟩
    · exact Or.inr (mem_interior_peel_of_le_height hyk)
  set B : Set Plane := {y₁p, y₁m, y₂p, y₂m} with hBdef
  have hB : B.Finite := by simp [hBdef]
  have hxB := (h62 φ B hB).2 x p hp ⟨y₁p, y₁m, y₂p, y₂m, ⟨h1p, by simp [hBdef]⟩, ⟨h1m, by simp [hBdef]⟩,
    ⟨h2p, by simp [hBdef]⟩, ⟨h2m, by simp [hBdef]⟩⟩
  obtain ⟨hBflat, hBhalf⟩ := ((hdur φ B hB.isCompact).1 x).1 hxB
  have hyB : ∀ y ∈ B, y ∈ A' ∨ y ∈ interior (paretoHull φ A') := by
    intro y hyB'
    simp only [hBdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hyB'
    rcases hyB' with rfl | rfl | rfl | rfl
    exacts [hready _ r1p, hready _ r1m, hready _ r2p, hready _ r2m]
  have hxA' : x ∈ interior (paretoHull φ A') := by
    refine ((hdur φ A' hA'c).1 x).2 ⟨fun p' hp' => ?_, fun q hq => ?_⟩
    · obtain ⟨y, hyB', hyx⟩ := Set.nonempty_iff_ne_empty.2 (hBflat p' hp')
      rcases hyB y hyB' with hyA' | hyP
      · exact Set.nonempty_iff_ne_empty.1 ⟨y, hyA', hyx⟩
      · obtain ⟨a', ha'A, ha'y⟩ :=
          Set.nonempty_iff_ne_empty.2 ((((hdur φ A' hA'c).1 y).1 hyP).1 p' hp')
        exact Set.nonempty_iff_ne_empty.1
          ⟨a', ha'A, mem_vadd_interior_trans (fun u hu v hv => PlanarNorm.add_mem_flatCone hu hv) hyx ha'y⟩
    · obtain ⟨y, hyB', hyx⟩ := Set.nonempty_iff_ne_empty.2 (hBhalf q hq)
      rcases hyB y hyB' with hyA' | hyP
      · exact Set.nonempty_iff_ne_empty.1 ⟨y, hyA', hyx⟩
      · obtain ⟨a', ha'A, ha'y⟩ :=
          Set.nonempty_iff_ne_empty.2 ((((hdur φ A' hA'c).1 y).1 hyP).2 q hq)
        exact Set.nonempty_iff_ne_empty.1
          ⟨a', ha'A, mem_vadd_interior_trans (fun u hu v hv => add_mem_halfspace hu hv) hyx ha'y⟩
  rw [hA'def, ← peel_succ, mem_interior_peel_iff_le_height A x (Nat.le_add_left 1 k)] at hxA'
  exact hxA'

/-! ### Hoeffding's inequality for two cells per level -/

/-- **Hoeffding bound for the good levels, two cells per level** (used in place of the strong
law of large numbers): let `Y` be a Poisson
point process with mean measure `μ`, and `C ℓ c` (`ℓ < m`, `c : Fin 2`) pairwise disjoint measurable cells of finite
mean measure `≥ 3`. If `G ω` contains every level `ℓ < m` whose two cells meet `Y ω`, then
`P(4 #G < m) ≤ exp(-m/4)`. The `2m` indicators of empty cells are independent with mean `e^{-μ(C)} ≤ 1/8`; at most
`Z` levels are bad, `Z` their sum, and Hoeffding's inequality gives `P(Z - E Z ≥ m/2) ≤ exp(-(m/2)²/(2 · 2m/4))`. -/
theorem measure_lt_card_goodLevels_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set Plane} {μ : Measure Plane} (hY : IsPoissonPointProcess P Y μ) (m : ℕ)
    (C : ℕ → Fin 2 → Set Plane) (hCm : ∀ ℓ c, MeasurableSet (C ℓ c)) (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hC3 : ∀ ℓ < m, ∀ c, ENNReal.ofReal 3 ≤ μ (C ℓ c))
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (G : Ω → Finset ℕ) (hG : ∀ ω, ∀ ℓ < m, (∀ c, (Y ω ∩ C ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 4))) := by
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
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindX' hsub (ε := (m : ℝ) / 2) (by positivity)
  have hsubset : {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ⊆ {ω | (m : ℝ) / 2 ≤ ∑ j, X' j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_le] at hω ⊢
    have h1 := hcount ω
    have h2 : ∑ j, X' j ω = ∑ j, Z j ω - ∑ j, ∫ ω', Z j ω' ∂P := Finset.sum_sub_distrib _ _
    have h3 : ∑ j : Fin (m * 2), ∫ ω', Z j ω' ∂P ≤ ∑ j : Fin (m * 2), (1 / 8 : ℝ) :=
      Finset.sum_le_sum fun j _ => hEZ j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    rw [h2]
    linarith
  have hexp : -((m : ℝ) / 2) ^ 2 / (2 * ∑ j ∈ (Finset.univ : Finset (Fin (m * 2))),
      (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -((m : ℝ) / 4) := by
    simp only [sub_zero, nnnorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rcases eq_or_ne (m : ℝ) 0 with hm | hm
    · rw [hm]; ring
    · field_simp
      ring
  calc P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ P {ω | (m : ℝ) / 2 ≤ ∑ j, X' j ω} := measure_mono hsubset
    _ = ENNReal.ofReal (P.real {ω | (m : ℝ) / 2 ≤ ∑ j, X' j ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 4))) := by
      refine ENNReal.ofReal_le_ofReal (hH.trans_eq ?_)
      rw [← hexp]
      push_cast
      rfl

/-! ### The cells in a frame -/

/-- The coordinates in a frame are unique: `α e₁ + β e₂ = α' e₁ + β' e₂` with `e₁ × e₂ ≠ 0` forces `α = α'`,
`β = β'`. -/
lemma frame_coord_unique {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) {α β α' β' : ℝ}
    (h : α • e₁ + β • e₂ = α' • e₁ + β' • e₂) : α = α' ∧ β = β' := by
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  unfold cross at he
  constructor
  · have : (α - α') * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = 0 := by linear_combination e₂ 1 * h0 - e₂ 0 * h1
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' he
  · have : (β - β') * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = 0 := by linear_combination e₁ 0 * h1 - e₁ 1 * h0
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' he

/-- The coordinate rectangle of a cell: `{z | -z₁ ∈ [(ℓ+1) h₁, (ℓ+1) h₁ + h₁/2], σ z₂ ∈ [(ℓ+1) h₂, (ℓ+1) h₂ + h₂/2]}`,
`σ = halfSign c`; the cell is its image under `z ↦ x₀ + z₁ e₁ + z₂ e₂`. -/
def planarGrowthParam (h₁ h₂ : ℝ) (ℓ : ℕ) (c : Fin 2) : Set Plane :=
  {z | (ℓ + 1) * h₁ ≤ -z 0 ∧ -z 0 ≤ (ℓ + 1) * h₁ + h₁ / 2 ∧
    (ℓ + 1) * h₂ ≤ halfSign c * z 1 ∧ halfSign c * z 1 ≤ (ℓ + 1) * h₂ + h₂ / 2}

lemma planarGrowthCell_eq_image {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) (x₀ : Plane) (h₁ h₂ : ℝ) (ℓ : ℕ)
    (c : Fin 2) :
    planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c = x₀ +ᵥ (qLinearEquiv he '' planarGrowthParam h₁ h₂ ℓ c) := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨α, β, h1, h2, h3, h4, rfl⟩
    refine ⟨pt α β, ⟨h1, h2, h3, h4⟩, ?_⟩
    rw [qLinearEquiv_apply, pt_zero, pt_one]
    abel
  · rintro ⟨z, ⟨h1, h2, h3, h4⟩, hz⟩
    rw [qLinearEquiv_apply] at hz
    refine ⟨z 0, z 1, h1, h2, h3, h4, ?_⟩
    rw [hz]
    abel

lemma measurableSet_planarGrowthParam (h₁ h₂ : ℝ) (ℓ : ℕ) (c : Fin 2) :
    MeasurableSet (planarGrowthParam h₁ h₂ ℓ c) := by
  have h0 : Measurable fun z : Plane => z 0 := (continuous_coord 0).measurable
  have h1 : Measurable fun z : Plane => z 1 := (continuous_coord 1).measurable
  exact (measurableSet_le measurable_const h0.neg).inter ((measurableSet_le h0.neg measurable_const).inter
    ((measurableSet_le measurable_const (h1.const_mul _)).inter
      (measurableSet_le (h1.const_mul _) measurable_const)))

lemma measurableSet_planarGrowthCell {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) (x₀ : Plane) (h₁ h₂ : ℝ) (ℓ : ℕ)
    (c : Fin 2) : MeasurableSet (planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c) := by
  rw [planarGrowthCell_eq_image he]
  let em : Plane ≃ᵐ Plane := (qLinearEquiv he).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hem : ⇑em = ⇑(qLinearEquiv he) := rfl
  have := em.measurableSet_image.2 (measurableSet_planarGrowthParam h₁ h₂ ℓ c)
  rw [hem] at this
  exact this.const_vadd x₀

/-- Lebesgue measure of the closed rectangle `[a, b]`. -/
private lemma volume_rect_eq_aux (a b : Plane) :
    volume (rect a b) = ENNReal.ofReal (b 0 - a 0) * ENNReal.ofReal (b 1 - a 1) := by
  have hset : rect a b = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi ![Set.Icc (a 0) (b 0), Set.Icc (a 1) (b 1)] := by
    ext z
    simp [rect, Fin.forall_fin_two, and_assoc]
  rw [hset, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => by fin_cases i <;> simp).nullMeasurableSet,
    MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp

lemma volume_planarGrowthParam {h₁ h₂ : ℝ} (ℓ : ℕ) (c : Fin 2) :
    volume (planarGrowthParam h₁ h₂ ℓ c) = ENNReal.ofReal (h₁ / 2) * ENNReal.ofReal (h₂ / 2) := by
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · have : planarGrowthParam h₁ h₂ ℓ 0 =
        rect (pt (-((ℓ + 1) * h₁ + h₁ / 2)) ((ℓ + 1) * h₂)) (pt (-((ℓ + 1) * h₁)) ((ℓ + 1) * h₂ + h₂ / 2)) := by
      ext z
      simp only [planarGrowthParam, rect, Set.mem_setOf_eq, pt_zero, pt_one, halfSign_zero, one_mul]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [this, volume_rect_eq_aux]
    simp only [pt_zero, pt_one]
    congr 2 <;> ring
  · have : planarGrowthParam h₁ h₂ ℓ 1 =
        rect (pt (-((ℓ + 1) * h₁ + h₁ / 2)) (-((ℓ + 1) * h₂ + h₂ / 2))) (pt (-((ℓ + 1) * h₁)) (-((ℓ + 1) * h₂))) := by
      ext z
      simp only [planarGrowthParam, rect, Set.mem_setOf_eq, pt_zero, pt_one, halfSign_one, neg_one_mul]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [this, volume_rect_eq_aux]
    simp only [pt_zero, pt_one]
    congr 2 <;> ring

/-- The determinant of the frame map `z ↦ z₁ e₁ + z₂ e₂`. -/
noncomputable def frameDet {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) : ℝ :=
  LinearMap.det ((qLinearEquiv he : Plane ≃ₗ[ℝ] Plane) : Plane →ₗ[ℝ] Plane)

lemma frameDet_ne_zero {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) : frameDet he ≠ 0 :=
  (qLinearEquiv he).isUnit_det'.ne_zero

/-- The area of a cell is `|det| (h₁/2) (h₂/2)`. -/
lemma volume_planarGrowthCell {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) (x₀ : Plane) (h₁ h₂ : ℝ) (ℓ : ℕ)
    (c : Fin 2) :
    volume (planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c) =
      ENNReal.ofReal |frameDet he| * (ENNReal.ofReal (h₁ / 2) * ENNReal.ofReal (h₂ / 2)) := by
  rw [planarGrowthCell_eq_image he, measure_vadd, frameDet]
  have := Measure.addHaar_image_linearMap volume ((qLinearEquiv he : Plane ≃ₗ[ℝ] Plane) : Plane →ₗ[ℝ] Plane)
    (planarGrowthParam h₁ h₂ ℓ c)
  rw [LinearEquiv.coe_coe] at this
  rw [this, volume_planarGrowthParam]

/-- Distinct cells are disjoint (different signs, or different levels with one sign). -/
lemma planarGrowthCell_disjoint {e₁ e₂ x₀ : Plane} (he : cross e₁ e₂ ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) {ℓ ℓ' : ℕ} {c c' : Fin 2} (hne : (ℓ, c) ≠ (ℓ', c')) :
    Disjoint (planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c) (planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ' c') := by
  rw [Set.disjoint_left]
  rintro x ⟨α, β, a1, a2, a3, a4, rfl⟩ ⟨α', β', b1, b2, b3, b4, hx⟩
  obtain ⟨rfl, rfl⟩ := frame_coord_unique he (add_left_cancel hx).symm
  have hl1 : (0 : ℝ) < (ℓ + 1) * h₂ := by positivity
  have hl1' : (0 : ℝ) < (ℓ' + 1) * h₂ := by positivity
  by_cases hcc : c = c'
  · subst hcc
    have hℓ : ℓ ≠ ℓ' := fun h' => hne (by rw [h'])
    rcases Nat.lt_or_gt_of_ne hℓ with hlt | hlt
    · have : (ℓ : ℝ) + 1 ≤ ℓ' := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hh₁.le
      linarith
    · have : (ℓ' : ℝ) + 1 ≤ ℓ := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hh₁.le
      linarith
  · fin_cases c <;> fin_cases c' <;> simp at hcc <;> norm_num [halfSign] at a3 b3 <;> linarith

/-- The cells of the levels `ℓ < m` lie in the box `x₀ + frameRect e₁ e₂ (-a) 0 (-b) b` when `(m+1) h₁ ≤ a`,
`(m+1) h₂ ≤ b`. -/
lemma planarGrowthCell_subset {e₁ e₂ x₀ : Plane} {h₁ h₂ a b : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {m ℓ : ℕ}
    (hℓ : ℓ < m) (hma : ((m : ℝ) + 1) * h₁ ≤ a) (hmb : ((m : ℝ) + 1) * h₂ ≤ b) (c : Fin 2) :
    planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c ⊆ x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b := by
  rintro x ⟨α, β, h1, h2, h3, h4, rfl⟩
  have hℓ' : (ℓ : ℝ) + 1 ≤ m := by exact_mod_cast hℓ
  have hm1 := mul_le_mul_of_nonneg_right hℓ' hh₁.le
  have hm2 := mul_le_mul_of_nonneg_right hℓ' hh₂.le
  have hl1 : (0 : ℝ) < (ℓ + 1) * h₁ := by positivity
  have hβ : |β| ≤ (ℓ + 1) * h₂ + h₂ / 2 := by
    have e : |β| = |halfSign c * β| := by rw [abs_mul, abs_halfSign, one_mul]
    have : (0 : ℝ) ≤ (ℓ + 1) * h₂ := by positivity
    rw [e, abs_le]
    constructor <;> linarith
  have hβ' := abs_le.1 hβ
  exact mem_vadd_frameRect.2 ⟨α, β, by linarith, by linarith, by linarith, by linarith, rfl⟩

/-- The mean of a cell is at least `3` when `n f(x₀) |det| h₁ h₂ ≥ 24`: on the box the intensity is
`n f ≥ n f(x₀)/2` and the cell has area `|det| h₁ h₂/4`. -/
lemma ofReal_three_le_poissonIntensity_planarGrowthCell {U : Set Plane} {f : Plane → ℝ} {e₁ e₂ x₀ : Plane}
    (he : cross e₁ e₂ ≠ 0) {a b h₁ h₂ : ℝ} {n : ℕ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hbox : x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x}) (hfx₀ : 0 < f x₀)
    (hprod : 24 ≤ (n : ℝ) * f x₀ * |frameDet he| * (h₁ * h₂))
    {m ℓ : ℕ} (hℓ : ℓ < m) (hma : ((m : ℝ) + 1) * h₁ ≤ a) (hmb : ((m : ℝ) + 1) * h₂ ≤ b) (c : Fin 2) :
    ENNReal.ofReal 3 ≤
      poissonIntensity U (fun x => (n : ℝ) * f x) (planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c) := by
  set B := planarGrowthCell e₁ e₂ x₀ h₁ h₂ ℓ c with hBdef
  have hBm : MeasurableSet B := measurableSet_planarGrowthCell he _ _ _ _ _
  have hBsub : B ⊆ x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b := planarGrowthCell_subset hh₁ hh₂ hℓ hma hmb c
  have hBU : B ∩ U = B := Set.inter_eq_left.2 fun z hz => (hbox (hBsub hz)).1
  rw [poissonIntensity_apply _ _ hBm, hBU]
  have hvol := volume_planarGrowthCell he x₀ h₁ h₂ ℓ c
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ENNReal.ofReal 3 ≤ ENNReal.ofReal ((n : ℝ) * (f x₀ / 2)) * volume B := by
        rw [hvol, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ h₁ / 2),
          ← ENNReal.ofReal_mul (abs_nonneg (frameDet he)),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) * (f x₀ / 2))]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ _ in B, ENNReal.ofReal ((n : ℝ) * (f x₀ / 2)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in B, ENNReal.ofReal ((n : ℝ) * f x) :=
        setLIntegral_mono' hBm fun x hx => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hbox (hBsub hx)).2.le hn')

/-! ### The counting step -/

/-- **The counting step of Lemma 7.5** (Step 1, repaired as in Lemma 7.4), with
`κ = √(24/|det|)`: for each rational `(x₀, a, b)` with `x₀ + frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {f > f(x₀)/2}`,
`P(4 #good < m_n) ≤ exp(-m_n/4) ≤ e^{1/2} exp(-(√(ab f(x₀))/(4κ)) √n)`, which is summable in `n`; the Borel-Cantelli
lemma over the countable family of `(x₀, a, b)` gives one event of probability one. -/
theorem lemma75CellCountStep_holds : Lemma75CellCountStep.{u} := by
  intro e₁ e₂ he
  set D := |frameDet he| with hDdef
  have hD : 0 < D := abs_pos.2 (frameDet_ne_zero he)
  set κ := Real.sqrt (24 / D) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκ2 : κ ^ 2 = 24 / D := Real.sq_sqrt (by positivity)
  refine ⟨κ, hκ, ?_⟩
  intro U f hU hUb hf Ω _ P _ X hX
  classical
  let cond : Plane → ℚ → ℚ → Prop := fun x₀ a b =>
    0 < a ∧ 0 < b ∧ x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x}
  let bad : Plane → ℚ → ℚ → ℕ → Set Ω := fun x₀ a b n => {ω | cond x₀ a b ∧
    ¬ ((planarGrowthDepth κ a b (f x₀) n : ℝ) ≤
      4 * ((planarGrowthGoodLevels e₁ e₂ (X n ω) x₀ (planarGrowthSide₁ κ a b (f x₀) n)
        (planarGrowthSide₂ κ a b (f x₀) n) (planarGrowthDepth κ a b (f x₀) n)).card : ℝ))}
  let E : ℚ × ℚ × ℚ × ℚ → ℕ → Set Ω := fun i n => bad (pt i.1 i.2.1) i.2.2.1 i.2.2.2 n
  have hsum : ∀ i, ∑' n, P (E i n) ≠ ∞ := by
    rintro ⟨r₁, r₂, a, b⟩
    set x₀ : Plane := pt r₁ r₂
    by_cases hc : cond x₀ a b
    · obtain ⟨ha, hb, hbox⟩ := hc
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have hx₀box : x₀ ∈ x₀ +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b :=
        mem_vadd_frameRect.2 ⟨0, 0, by linarith, le_rfl, by linarith, hb'.le, by simp⟩
      have hfx₀ : 0 < f x₀ := by have := (hbox hx₀box).2; linarith
      set d := Real.sqrt ((a : ℝ) * b) with hd
      have hdpos : 0 < d := Real.sqrt_pos.2 (by positivity)
      have hsf : 0 < Real.sqrt (f x₀) := Real.sqrt_pos.2 hfx₀
      set ε := d * Real.sqrt (f x₀) / (4 * κ) with hε
      have hεpos : 0 < ε := by positivity
      set B : ℕ → ℝ := fun n => Real.exp (1 / 2) * Real.exp (-(ε * Real.sqrt n)) with hB
      have hBsum : Summable B := by
        refine Summable.mul_left _ ((summable_nat_add_iff 1).1 ?_)
        refine (summable_exp_neg_mul_sqrt hεpos one_pos).congr fun n => ?_
        simp only [one_mul, Nat.cast_add, Nat.cast_one]
      have hbound : ∀ n, P (E (r₁, r₂, a, b) n) ≤ ENNReal.ofReal (B n) := by
        intro n
        set m := planarGrowthDepth κ a b (f x₀) n with hmdef
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · have : E (r₁, r₂, a, b) n = ∅ := by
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
              simp [planarGrowthDepth, planarGrowthSide] at hm1
            · exact hn0
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          set h := planarGrowthSide κ (f x₀) n with hhdef
          set h₁ := planarGrowthSide₁ κ a b (f x₀) n with hh₁def
          set h₂ := planarGrowthSide₂ κ a b (f x₀) n with hh₂def
          have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
          have hsqfn : Real.sqrt (f x₀ * n) = Real.sqrt (f x₀) * Real.sqrt n := Real.sqrt_mul hfx₀.le _
          have hh : 0 < h := by
            rw [hhdef, planarGrowthSide, hsqfn]
            positivity
          have hdh : d / h = d * Real.sqrt (f x₀) / κ * Real.sqrt n := by
            rw [hhdef, planarGrowthSide, hsqfn]
            field_simp
          have hfl1 : 1 ≤ ⌊d / h⌋₊ := by
            rw [hmdef, planarGrowthDepth, ← hd, ← hhdef] at hm1
            omega
          have hmcast : (m : ℝ) + 1 = ⌊d / h⌋₊ := by
            rw [hmdef, planarGrowthDepth, ← hd, ← hhdef, Nat.cast_sub hfl1, Nat.cast_one, sub_add_cancel]
          have hm1' : ((m : ℝ) + 1) * h ≤ d := by
            rw [hmcast]
            calc (⌊d / h⌋₊ : ℝ) * h ≤ (d / h) * h :=
                  mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
              _ = d := div_mul_cancel₀ _ hh.ne'
          have hm2 : d / h - 2 ≤ m := by
            have := Nat.lt_floor_add_one (d / h)
            rw [← hmcast] at this
            linarith
          have hh₁ : 0 < h₁ := by
            rw [hh₁def, planarGrowthSide₁, ← hhdef, ← hd]
            positivity
          have hh₂ : 0 < h₂ := by
            rw [hh₂def, planarGrowthSide₂, ← hhdef, ← hd]
            positivity
          have hma : ((m : ℝ) + 1) * h₁ ≤ a := by
            rw [hh₁def, planarGrowthSide₁, ← hhdef, ← hd,
              show ((m : ℝ) + 1) * (a * h / d) = a * (((m : ℝ) + 1) * h) / d by ring, div_le_iff₀ hdpos]
            exact mul_le_mul_of_nonneg_left hm1' ha'.le
          have hmb : ((m : ℝ) + 1) * h₂ ≤ b := by
            rw [hh₂def, planarGrowthSide₂, ← hhdef, ← hd,
              show ((m : ℝ) + 1) * (b * h / d) = b * (((m : ℝ) + 1) * h) / d by ring, div_le_iff₀ hdpos]
            exact mul_le_mul_of_nonneg_left hm1' hb'.le
          have hprod : 24 ≤ (n : ℝ) * f x₀ * D * (h₁ * h₂) := by
            have hab : d ^ 2 = (a : ℝ) * b := Real.sq_sqrt (by positivity)
            have hab0 : (a : ℝ) * b ≠ 0 := by positivity
            have hh2 : h ^ 2 = κ ^ 2 / (f x₀ * n) := by
              rw [hhdef, planarGrowthSide, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ f x₀ * n)]
            have h12 : h₁ * h₂ = (a : ℝ) * b * h ^ 2 / d ^ 2 := by
              rw [hh₁def, hh₂def, planarGrowthSide₁, planarGrowthSide₂, ← hhdef, ← hd]
              ring
            rw [h12, hab, mul_div_cancel_left₀ _ hab0, hh2, hκ2, div_div, mul_div_assoc',
              le_div_iff₀ (mul_pos hD (mul_pos hfx₀ hn'))]
            nlinarith
          have hsubE : E (r₁, r₂, a, b) n ⊆ {ω | ¬ ((m : ℝ) ≤
              4 * ((planarGrowthGoodLevels e₁ e₂ (X n ω) x₀ h₁ h₂ m).card : ℝ))} := fun ω hω => hω.2
          have htail := measure_lt_card_goodLevels_two_le (hX n) m (planarGrowthCell e₁ e₂ x₀ h₁ h₂)
            (fun ℓ c => measurableSet_planarGrowthCell he _ _ _ _ _)
            (fun ℓ c => hf.poissonIntensity_lt_top hUb n _)
            (fun ℓ hℓ c => ofReal_three_le_poissonIntensity_planarGrowthCell he hh₁ hh₂ hbox hfx₀ hprod hℓ
              hma hmb c)
            (fun ℓ ℓ' c c' hne => planarGrowthCell_disjoint he hh₁ hh₂ hne)
            (fun ω => planarGrowthGoodLevels e₁ e₂ (X n ω) x₀ h₁ h₂ m)
            (fun ω ℓ hℓ hgood => by
              simp only [planarGrowthGoodLevels, Finset.mem_filter, Finset.mem_range]
              exact ⟨hℓ, hgood⟩)
          refine (measure_mono hsubE).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
          show _ ≤ Real.exp (1 / 2) * Real.exp (-(ε * Real.sqrt n))
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : ε * Real.sqrt n = d / h / 4 := by rw [hε, hdh]; field_simp
          rw [this]
          linarith
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hBsum]
      exact ENNReal.ofReal_ne_top
    · have : ∀ n, E (r₁, r₂, a, b) n = ∅ := fun n => by
        ext ω
        simp only [E, bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hc
      simp [this]
  filter_upwards [ae_forall_eventually_not_mem hsum] with ω hω
  intro x₀ hx₀ a b ha hb hbox
  obtain ⟨r₁, r₂, rfl⟩ := hx₀
  filter_upwards [hω (r₁, r₂, a, b)] with n hn
  by_contra hcon
  exact hn ⟨⟨ha, hb, hbox⟩, hcon⟩

/-! ### Lemma 7.5 -/

/-- **Lemma 7.5 in a peeling frame** (the form used by the proof of Lemma 7.1), unconditionally. -/
theorem frameGrowth {φ : PlanarNorm} {e₁ e₂ : Plane} (hframe : IsPeelingFrame φ e₁ e₂) (he : cross e₁ e₂ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ FrameGrowth.{u} φ e₁ e₂ c :=
  frameGrowth_of_steps lemma75CellCountStep_holds hframe he

/-- **Lemma 7.5** (`lemma:unidirectional-growth`), from Lemma 6.2
(`lemma:cone-reduction`) and Theorem 2.1 (Durier-Michelot), with `ρ(t) = √t/(8 κ)`, `κ = √(24/|det|)` for the frame
map of the standard basis. The strong law of large numbers is replaced by Hoeffding's inequality and the
Borel-Cantelli lemma (valid for every coupling of the `X_{nf}`), the event is indexed by `(x₀, a, b) ∈ ℚ² × ℚ × ℚ`. -/
theorem lemma75 (h62 : Lemma62ConeReductionStmt) (hdur : Thm21DurierStmt) :
    Lemma75UnidirectionalGrowthStmt.{u} :=
  lemma75_of_steps (lemma75ConeLayerStep_of_lemma62_thm21 h62 hdur) lemma75CellCountStep_holds

/-- **Lemma 7.1** (`lemma:degenerate-directions-dual-1`
with the repair described in `DualOne`), from Lemma 6.2 (`lemma:cone-reduction`) and Theorem 2.1
(Durier-Michelot), through Lemma 7.5 in the four frames `(±w_p, v_p)`, `(±v_p, w_p)` (no affine normalization of
the process). -/
theorem lemma71 (h62 : Lemma62ConeReductionStmt) (hdur : Thm21DurierStmt) : Lemma71DualOneStmt.{u} :=
  lemma71_of_steps (lemma75ConeLayerStep_of_lemma62_thm21 h62 hdur) lemma75CellCountStep_holds

end ParetoPeeling
