import ParetoPeeling.Statements.Section7

/-! # Proposition 7.2 (`prop:LLN`): a sub-cube of mean `γ`, by the intermediate value theorem

Proposition 7.2 (`Prop72LLNStmt`). Write the cube as
`R = c + [-s/2, s/2]²` with `s = n^{-1/2}` (the printed proof has `n^{1/2}`, a typo for `n^{-1/2}`) and put
`R(t) = c + [-ts/2, ts/2]²` for `t ∈ [0, 1]`, so that `R(t) ⊆ R`, `R(t)` is a cube of side `ts`, and
`F(t) = ∫_{R(t)} n f` is the mean measure of `R(t)` for the intensity `n f`.

* `f ∈ L^∞(R)` (`R` is compact) gives `F(t') - F(t) ≤ n C (vol R(t') - vol R(t)) ≤ 2 n C s² (t' - t)`, so `F` is
  Lipschitz, hence continuous, on `[0, 1]` (`continuousOn_intensity_cube`);
* `F(0) = 0` (a degenerate cube is Lebesgue-null) and `F(1) ≥ γ n s² = γ` since `f ≥ γ` on `R`;
* by the intermediate value theorem there is `t ∈ (0, 1]` with `F(t) = γ`; `R' = R(t)` is a cube of side `ts > 0`;
* the void probability `P{X ∩ R' = ∅} = exp(-F(t)) = exp(-γ)` (`IsPoissonPointProcess.measure_inter_eq_empty`) gives
  `P{X ∩ R' ≠ ∅} = 1 - exp(-γ)`, and the event is measurable since the count `#(X ∩ R')` is.

Main result: `prop72 : Prop72LLNStmt`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace ParetoPeeling

universe u

/-! ## Cubes -/

/-- The closed cube of side `ℓ` centred at `c`, `c + [-ℓ/2, ℓ/2]²` (the form of `IsCube`). -/
private def cube (c : Plane) (ℓ : ℝ) : Set Plane :=
  c +ᵥ rect (pt (-(ℓ / 2)) (-(ℓ / 2))) (pt (ℓ / 2) (ℓ / 2))

/-- `cube c ℓ` is a cube of side `ℓ`. -/
private lemma isCube_cube (c : Plane) (ℓ : ℝ) : IsCube (cube c ℓ) ℓ := ⟨c, rfl⟩

/-- Lebesgue measure of the closed rectangle `[a, b]`. -/
private lemma volume_rect_eq (a b : Plane) :
    volume (rect a b) = ENNReal.ofReal (b 0 - a 0) * ENNReal.ofReal (b 1 - a 1) := by
  have hset : rect a b = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi ![Icc (a 0) (b 0), Icc (a 1) (b 1)] := by
    ext z
    simp [rect, Fin.forall_fin_two, and_assoc]
  rw [hset, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => by fin_cases i <;> simp).nullMeasurableSet,
    MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp

/-- A closed rectangle is compact. -/
private lemma isCompact_rect_aux (a b : Plane) : IsCompact (rect a b) := by
  have h : rect a b =
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹' Set.Icc (WithLp.ofLp a) (WithLp.ofLp b) := by
    ext z
    simp [rect, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
    tauto
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_Icc

/-- A translate of a closed rectangle is compact. -/
theorem isCompact_vadd_rect (c x y : Plane) : IsCompact (c +ᵥ rect x y) :=
  (isCompact_rect_aux x y).vadd c

/-- A translate of a closed rectangle is Lebesgue measurable (it is closed). -/
theorem measurableSet_vadd_rect (c x y : Plane) : MeasurableSet (c +ᵥ rect x y) :=
  (isCompact_vadd_rect c x y).isClosed.measurableSet

/-- The Lebesgue measure of the translate `c + [-r, r]²` of the centred square of half-side `r ≥ 0` is `(2r)²`
(Proposition 7.2, `prop:LLN`). -/
theorem volume_vadd_rect_centered (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (c +ᵥ rect (pt (-r) (-r)) (pt r r)) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rw [measure_vadd, volume_rect_eq]
  simp only [pt_zero, pt_one]
  rw [← ENNReal.ofReal_mul (by linarith), show r - -r = 2 * r by ring, sq]

/-- The volume of a cube of side `ℓ ≥ 0` is `ℓ²`. -/
private lemma volume_cube (c : Plane) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : volume (cube c ℓ) = ENNReal.ofReal (ℓ ^ 2) := by
  rw [cube, volume_vadd_rect_centered c (by linarith)]
  congr 2
  ring

/-- A cube is compact. -/
private lemma isCompact_cube (c : Plane) (ℓ : ℝ) : IsCompact (cube c ℓ) := isCompact_vadd_rect _ _ _

/-- A cube is measurable. -/
private lemma measurableSet_cube (c : Plane) (ℓ : ℝ) : MeasurableSet (cube c ℓ) := measurableSet_vadd_rect _ _ _

/-- Cubes with the same centre are nested. -/
private lemma cube_mono (c : Plane) {ℓ ℓ' : ℝ} (hℓ : ℓ ≤ ℓ') : cube c ℓ ⊆ cube c ℓ' := by
  refine vadd_set_mono fun z hz => ?_
  simp only [rect, mem_setOf_eq, pt_zero, pt_one] at hz ⊢
  refine ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

/-! ## Bounds on the mean measure -/

/-- If `g ≤ M` a.e. on `S`, the intensity `g dx` of a measurable `B ⊆ S` is at most `M |B|`. -/
private lemma intensity_le {g : Plane → ℝ} {M : ℝ} {S B : Set Plane} (hB : MeasurableSet B) (hBS : B ⊆ S)
    (hM : ∀ᵐ x ∂volume.restrict S, g x ≤ M) :
    poissonIntensity Set.univ g B ≤ ENNReal.ofReal M * volume B := by
  rw [poissonIntensity_apply _ _ hB, Set.inter_univ, ← setLIntegral_const]
  exact lintegral_mono_ae
    ((ae_restrict_of_ae_restrict_of_subset hBS hM).mono fun x hx => ENNReal.ofReal_le_ofReal hx)

/-- If `g ≥ m` on a measurable `B`, the intensity `g dx` of `B` is at least `m |B|`. -/
private lemma le_intensity {g : Plane → ℝ} {m : ℝ} {B : Set Plane} (hB : MeasurableSet B)
    (hm : ∀ x ∈ B, m ≤ g x) : ENNReal.ofReal m * volume B ≤ poissonIntensity Set.univ g B := by
  rw [poissonIntensity_apply _ _ hB, Set.inter_univ, ← setLIntegral_const]
  exact setLIntegral_mono' hB fun x hx => ENNReal.ofReal_le_ofReal (hm x hx)

/-- The mean measure of the cubes `R(t) = c + [-ts/2, ts/2]²` is Lipschitz, hence continuous, in `t ∈ [0, 1]`,
if the measure is at most `M` times Lebesgue measure on measurable subsets of `R(1)`. -/
private lemma continuousOn_measure_cube (μ : Measure Plane) (c : Plane) {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hμ : ∀ A, MeasurableSet A → A ⊆ cube c s → μ A ≤ ENNReal.ofReal M * volume A) :
    ContinuousOn (fun t : ℝ => (μ (cube c (t * s))).toReal) (Icc 0 1) := by
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, cube c (t * s) ⊆ cube c s := fun t ht =>
    cube_mono c (by nlinarith [ht.1, ht.2])
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, μ (cube c (t * s)) < ⊤ := fun t ht =>
    (hμ _ (measurableSet_cube _ _) (hsub t ht)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [volume_cube c (mul_nonneg ht.1 hs)]; exact ENNReal.ofReal_lt_top))
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t ≤ t' →
      (μ (cube c (t * s))).toReal ≤ (μ (cube c (t' * s))).toReal ∧
        (μ (cube c (t' * s))).toReal - (μ (cube c (t * s))).toReal ≤ (2 * M * s ^ 2) * (t' - t) := by
    intro t ht t' ht' htt'
    have hts : t * s ≤ t' * s := mul_le_mul_of_nonneg_right htt' hs
    have h0 : 0 ≤ t * s := mul_nonneg ht.1 hs
    refine ⟨ENNReal.toReal_mono (hfin t' ht').ne (measure_mono (cube_mono c hts)), ?_⟩
    have hsplit : μ (cube c (t * s)) + μ (cube c (t' * s) \ cube c (t * s)) = μ (cube c (t' * s)) := by
      rw [measure_add_sdiff (measurableSet_cube _ _).nullMeasurableSet,
        union_eq_self_of_subset_left (cube_mono c hts)]
    have hdiff : μ (cube c (t' * s) \ cube c (t * s)) ≤ ENNReal.ofReal (M * ((t' * s) ^ 2 - (t * s) ^ 2)) := by
      calc μ (cube c (t' * s) \ cube c (t * s))
          ≤ ENNReal.ofReal M * volume (cube c (t' * s) \ cube c (t * s)) :=
            hμ _ ((measurableSet_cube _ _).diff (measurableSet_cube _ _)) (sdiff_subset.trans (hsub t' ht'))
        _ = ENNReal.ofReal M * (volume (cube c (t' * s)) - volume (cube c (t * s))) := by
            rw [measure_sdiff (cube_mono c hts) (measurableSet_cube _ _).nullMeasurableSet
              (by rw [volume_cube c h0]; exact ENNReal.ofReal_ne_top)]
        _ = ENNReal.ofReal (M * ((t' * s) ^ 2 - (t * s) ^ 2)) := by
            rw [volume_cube c h0, volume_cube c (h0.trans hts), ← ENNReal.ofReal_sub _ (by positivity),
              ← ENNReal.ofReal_mul hM]
    have hdfin : μ (cube c (t' * s) \ cube c (t * s)) ≠ ⊤ := (hdiff.trans_lt ENNReal.ofReal_lt_top).ne
    have h1 : (μ (cube c (t * s))).toReal + (μ (cube c (t' * s) \ cube c (t * s))).toReal =
        (μ (cube c (t' * s))).toReal := by
      rw [← ENNReal.toReal_add (hfin t ht).ne hdfin, hsplit]
    have hbd : 0 ≤ M * ((t' * s) ^ 2 - (t * s) ^ 2) := by
      have : (t * s) ^ 2 ≤ (t' * s) ^ 2 := pow_le_pow_left₀ h0 hts 2
      exact mul_nonneg hM (by linarith)
    have h2 : (μ (cube c (t' * s) \ cube c (t * s))).toReal ≤ M * ((t' * s) ^ 2 - (t * s) ^ 2) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff
      rwa [ENNReal.toReal_ofReal hbd] at this
    have h3 : 0 ≤ M * s ^ 2 * (t' - t) * (2 - t' - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg hM (sq_nonneg s)) (sub_nonneg.2 htt')) (by linarith [ht.2, ht'.2])
    nlinarith [h1, h2, h3]
  have hK : 0 ≤ 2 * M * s ^ 2 := by positivity
  have hLip : LipschitzOnWith (Real.toNNReal (2 * M * s ^ 2)) (fun t : ℝ => (μ (cube c (t * s))).toReal)
      (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le' fun t ht t' ht' => ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total t t' with h | h
    · obtain ⟨h1, h2⟩ := key t ht t' ht' h
      have : |t - t'| = t' - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [this, abs_le]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := key t' ht' t ht h
      have : |t - t'| = t - t' := abs_of_nonneg (by linarith)
      rw [this, abs_le]
      constructor <;> linarith
  exact hLip.continuousOn

/-! ## The proposition -/

/-- **Proposition 7.2** (`prop:LLN`): for `n ≥ 1`, `γ > 0`,
`f ∈ L^∞_loc(ℝ²)` and a cube `R = c + [-s/2, s/2]²` of side `s = n^{-1/2}` on which `f ≥ γ`, the cube
`R' = R(t) = c + [-ts/2, ts/2]²`, where `t ∈ (0, 1]` is given by the intermediate value theorem applied to the
continuous function `t ↦ ∫_{R(t)} n f` (continuous because `f` is bounded on the compact `R`; it is `0` at `t = 0` and
at least `γ n s² = γ` at `t = 1`), satisfies `∫_{R'} n f = γ`; for a Poisson process `X` of intensity `n f`, the void
probability is `P{X ∩ R' = ∅} = exp(-γ)`, so `1{X ∩ R' ≠ ∅}` is `Bernoulli(1 - exp(-γ))`. -/
theorem prop72 : Prop72LLNStmt.{u} := by
  intro n hn γ hγ f hf R hR hfR
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (n : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  rw [← hs_def] at hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < s := hs_def ▸ Real.rpow_pos_of_pos hn0 _
  have hns : (n : ℝ) * s ^ 2 = 1 := by
    have h : s = (Real.sqrt n)⁻¹ := by rw [hs_def, Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]
    rw [h, inv_pow, Real.sq_sqrt hn0.le]
    exact mul_inv_cancel₀ hn0.ne'
  obtain ⟨c, hc⟩ := hR
  have hRc : R = cube c s := hc
  subst hRc
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (cube c s), f x ≤ C :=
    ⟨_, (ae_le_lpNorm_exponent_top (hf _ (isCompact_cube c s))).mono fun x hx => (Real.le_norm_self _).trans hx⟩
  set μ : Measure Plane := poissonIntensity Set.univ fun x => (n : ℝ) * f x with hμ_def
  set M : ℝ := (n : ℝ) * max C 0 with hM_def
  have hM0 : 0 ≤ M := by positivity
  have hμle : ∀ A, MeasurableSet A → A ⊆ cube c s → μ A ≤ ENNReal.ofReal M * volume A := fun A hA hAs =>
    intensity_le hA hAs (hC.mono fun x hx =>
      mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) hn0.le)
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, μ (cube c (t * s)) < ⊤ := fun t ht =>
    (hμle _ (measurableSet_cube _ _) (cube_mono c (by nlinarith [ht.1, ht.2]))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [volume_cube c (mul_nonneg ht.1 hs0.le)]; exact ENNReal.ofReal_lt_top))
  have hcont : ContinuousOn (fun t : ℝ => (μ (cube c (t * s))).toReal) (Icc 0 1) :=
    continuousOn_measure_cube μ c hs0.le hM0 hμle
  have hF0 : (μ (cube c (0 * s))).toReal = 0 := by
    have h : μ (cube c (0 * s)) = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ (cube c (0 * s)) ≤ ENNReal.ofReal M * volume (cube c (0 * s)) :=
            hμle _ (measurableSet_cube _ _) (cube_mono c (by simp [hs0.le]))
        _ = 0 := by rw [volume_cube c (by positivity)]; simp
    rw [h]; rfl
  have hμ1 : ENNReal.ofReal γ ≤ μ (cube c (1 * s)) := by
    rw [one_mul]
    have h := le_intensity (g := fun x => (n : ℝ) * f x) (m := (n : ℝ) * γ) (measurableSet_cube c s)
      (fun x hx => mul_le_mul_of_nonneg_left (hfR x hx) hn0.le)
    rwa [volume_cube c hs0.le, ← ENNReal.ofReal_mul (by positivity),
      show (n : ℝ) * γ * s ^ 2 = γ by linear_combination γ * hns] at h
  have hγ1 : γ ≤ (μ (cube c (1 * s))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (hfin 1 ⟨zero_le_one, le_rfl⟩).ne).1 hμ1
  have h0γ : (fun t : ℝ => (μ (cube c (t * s))).toReal) 0 ≤ γ := by
    show (μ (cube c (0 * s))).toReal ≤ γ
    rw [hF0]; exact hγ.le
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont ⟨h0γ, hγ1⟩
  have hFt' : (μ (cube c (t * s))).toReal = γ := hFt
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h => ?_
    rw [← h, hF0] at hFt'
    exact hγ.ne hFt'
  have hμfin : μ (cube c (t * s)) < ⊤ := hfin t ht
  refine ⟨cube c (t * s), ⟨t * s, mul_pos htpos hs0, isCube_cube c _⟩,
    cube_mono c (by nlinarith [ht.2]), ?_⟩
  intro Ω _ P _ X hX
  have hE : MeasurableSet {ω | X ω ∩ cube c (t * s) = ∅} := by
    have hm := hX.measurable_encard_inter _ (measurableSet_cube c (t * s)) hμfin
    have h : {ω | X ω ∩ cube c (t * s) = ∅} = (fun ω => (X ω ∩ cube c (t * s)).encard) ⁻¹' {0} := by
      ext ω; simp [Set.encard_eq_zero]
    rw [h]; exact hm (measurableSet_singleton 0)
  have hset : {ω | X ω ∩ cube c (t * s) ≠ ∅} = {ω | X ω ∩ cube c (t * s) = ∅}ᶜ := rfl
  rw [hset]
  refine ⟨hE.compl, ?_⟩
  rw [prob_compl_eq_one_sub hE, hX.measure_inter_eq_empty (measurableSet_cube _ _) hμfin, hFt',
    ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]

end ParetoPeeling
