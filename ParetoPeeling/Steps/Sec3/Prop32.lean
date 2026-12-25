import ParetoPeeling.Steps.Sec3.Prop31
import ParetoPeeling.Infra.NormGeometry

/-! # Proposition 3.2 (`prop:nds-consistency`) from the fixed-set bounds of Proposition 3.1

Proposition 3.2 is cited, not proved, in the paper; the cited texts
contain it only for one fixed `(v, x)` ([Cal], Lemma 5.3) or for constant intensity ([Cal16], Lemma 2; see the
docstring of `Prop32NDSConsistencyStmt`). It is derived here from the fixed-set upper bound of Proposition 3.1
(`Prop31FixedSetUpperStep`), with no new input:

* a finite chain `F ⊆ x + S_v` has a least element `y` and a greatest element `z` (`exists_least_of_isChain`,
  `exists_greatest_of_isChain`), so `F ⊆ [y, z]`, and since `z ≤ x` and `1 + ⟨y - x, v⟩ ≥ 0`,
  `(z₁ - y₁) v₁ + (z₂ - y₂) v₂ ≤ 1`, whence `|[y, z]| ≤ 1 / (4 v₁ v₂)` (arithmetic-geometric mean;
  `rect_bounds_of_mem_vadd_ndsSimplex`);
* rounding `y` down and `z` up to the grid `(m + 1)^{-1} ℤ²` puts `F` in one of finitely many boxes `R` with rational
  corners and `|R| ≤ 1 / (4 v₁ v₂) + O(1/m)`, on which Proposition 3.1's bound
  `ℓ(X_{nf} ∩ R ∩ {f ≤ c}) ≤ (2 √(c |R|) + ε) √n` holds for all large `n`;
* `2 √(c / (4 v₁ v₂)) = (c / (v₁ v₂))^{1/2}`, and `c ↓ sup_{x + S_v} f`, `m → ∞`, `ε → 0`.

The single event of probability one is that of `prop31_of_steps` (countably many boxes, levels and tolerances), so
the bound holds for all `v ∈ (0, ∞)²` and `x ∈ ℝ²` simultaneously, for every coupling of the `X_{nf}`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace Pointwise

namespace ParetoPeeling

universe u

/-! ## Deterministic lemmas -/

/-- Membership in the translated simplex `x + S_v`: `z ≤ x` and `⟨x - z, v⟩ ≤ 1`. -/
lemma mem_vadd_ndsSimplex_iff {x v z : Plane} :
    z ∈ x +ᵥ ndsSimplex v ↔ z 0 ≤ x 0 ∧ z 1 ≤ x 1 ∧ (x 0 - z 0) * v 0 + (x 1 - z 1) * v 1 ≤ 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, ndsSimplex, Set.mem_setOf_eq, vadd_eq_add, inner_eq_coord]
  simp only [PiLp.add_apply, PiLp.neg_apply]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by linarith, by linarith, by nlinarith⟩

/-- A finite nonempty chain for the component-wise order has a least element. -/
lemma exists_least_of_isChain {F : Finset Plane} (hF : IsChain CompLE (F : Set Plane)) (hne : F.Nonempty) :
    ∃ y ∈ F, ∀ c ∈ F, CompLE y c := by
  obtain ⟨p, hp, hpmin⟩ := F.exists_min_image (fun c : Plane => c 0) hne
  obtain ⟨q, hq, hqmin⟩ := F.exists_min_image (fun c : Plane => c 1) hne
  by_cases hpq : p = q
  · subst hpq
    exact ⟨p, hp, fun c hc => ⟨hpmin c hc, hqmin c hc⟩⟩
  · rcases hF (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq with h | h
    · exact ⟨p, hp, fun c hc => ⟨hpmin c hc, h.2.trans (hqmin c hc)⟩⟩
    · exact ⟨q, hq, fun c hc => ⟨h.1.trans (hpmin c hc), hqmin c hc⟩⟩

/-- A finite nonempty chain for the component-wise order has a greatest element. -/
lemma exists_greatest_of_isChain {F : Finset Plane} (hF : IsChain CompLE (F : Set Plane)) (hne : F.Nonempty) :
    ∃ z ∈ F, ∀ c ∈ F, CompLE c z := by
  obtain ⟨p, hp, hpmax⟩ := F.exists_max_image (fun c : Plane => c 0) hne
  obtain ⟨q, hq, hqmax⟩ := F.exists_max_image (fun c : Plane => c 1) hne
  by_cases hpq : p = q
  · subst hpq
    exact ⟨p, hp, fun c hc => ⟨hpmax c hc, hqmax c hc⟩⟩
  · rcases hF (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq with h | h
    · exact ⟨q, hq, fun c hc => ⟨(hpmax c hc).trans h.1, hqmax c hc⟩⟩
    · exact ⟨p, hp, fun c hc => ⟨hpmax c hc, (hqmax c hc).trans h.2⟩⟩

/-- `ℓ(A) ≤ N` as soon as every finite chain in `A` has at most `N` elements (an infinite chain has finite
subchains of every size). -/
lemma longestChain_le_of_forall_finset {A : Set Plane} {N : ℕ}
    (h : ∀ F : Finset Plane, (F : Set Plane) ⊆ A → IsChain CompLE (F : Set Plane) → F.card ≤ N) :
    longestChain A ≤ N := by
  refine iSup_le fun C => iSup_le fun hCA => iSup_le fun hCc => ?_
  by_cases hfin : C.Finite
  · have h1 := h hfin.toFinset (by rwa [hfin.coe_toFinset]) (by rwa [hfin.coe_toFinset])
    rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h1
  · obtain ⟨F, hFC, hFcard⟩ := Set.Infinite.exists_subset_card_eq hfin (N + 1)
    have h1 := h F (hFC.trans hCA) (hCc.mono hFC)
    omega

/-- **Boxes in the simplex** (the geometry behind the constant of Proposition 3.2): if `y ≤ z` both lie in
`x + S_v`, `v ∈ (0, ∞)²`, then `z₁ - y₁ ≤ 1/v₁`, `z₂ - y₂ ≤ 1/v₂` and `(z₁ - y₁)(z₂ - y₂) ≤ 1 / (4 v₁ v₂)`. -/
lemma rect_bounds_of_mem_vadd_ndsSimplex {x v y z : Plane} (hv0 : 0 < v 0) (hv1 : 0 < v 1)
    (hy : y ∈ x +ᵥ ndsSimplex v) (hz : z ∈ x +ᵥ ndsSimplex v) (hyz : CompLE y z) :
    z 0 - y 0 ≤ 1 / v 0 ∧ z 1 - y 1 ≤ 1 / v 1 ∧ (z 0 - y 0) * (z 1 - y 1) ≤ 1 / (4 * (v 0 * v 1)) := by
  rw [mem_vadd_ndsSimplex_iff] at hy hz
  obtain ⟨-, -, hy2⟩ := hy
  obtain ⟨hz0, hz1, -⟩ := hz
  obtain ⟨h0, h1⟩ := hyz
  have hs0 : 0 ≤ (z 0 - y 0) * v 0 := mul_nonneg (by linarith) hv0.le
  have hs1 : 0 ≤ (z 1 - y 1) * v 1 := mul_nonneg (by linarith) hv1.le
  have hs : (z 0 - y 0) * v 0 + (z 1 - y 1) * v 1 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hz0) hv0.le, mul_nonneg (sub_nonneg.2 hz1) hv1.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hv0]; linarith
  · rw [le_div_iff₀ hv1]; linarith
  · rw [le_div_iff₀ (by positivity)]
    have hsq := mul_le_mul hs hs (add_nonneg hs0 hs1) zero_le_one
    nlinarith [sq_nonneg ((z 0 - y 0) * v 0 - (z 1 - y 1) * v 1)]

/-- Rounding down to the grid `μ⁻¹ ℤ`: `⌊μ t⌋ / μ ≤ t < ⌊μ t⌋ / μ + 1/μ`. -/
lemma floor_div_bounds {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    (⌊μ * t⌋ : ℝ) / μ ≤ t ∧ t - 1 / μ < (⌊μ * t⌋ : ℝ) / μ := by
  have h1 := Int.floor_le (μ * t)
  have h2 := Int.lt_floor_add_one (μ * t)
  have e : (t - 1 / μ) * μ = μ * t - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hμ.ne']; ring
  constructor
  · rw [div_le_iff₀ hμ]; linarith
  · rw [lt_div_iff₀ hμ, e]; linarith

/-- Rounding up to the grid `μ⁻¹ ℤ`: `t < (⌊μ t⌋ + 1) / μ ≤ t + 1/μ`. -/
lemma floor_add_one_div_bounds {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    t < ((⌊μ * t⌋ : ℝ) + 1) / μ ∧ ((⌊μ * t⌋ : ℝ) + 1) / μ ≤ t + 1 / μ := by
  have h1 := Int.floor_le (μ * t)
  have h2 := Int.lt_floor_add_one (μ * t)
  have e : (t + 1 / μ) * μ = μ * t + 1 := by rw [add_mul, one_div, inv_mul_cancel₀ hμ.ne']; ring
  constructor
  · rw [lt_div_iff₀ hμ]; linarith
  · rw [div_le_iff₀ hμ, e]; linarith

/-- **Upper bound for one realization and one simplex** (deterministic part of Proposition 3.2): if, for all
rational boxes `R`, rational `c, ε > 0`, `ℓ(Y_n ∩ R ∩ T_c) ≤ (2 √(c |R|) + ε) √n` for large `n`, where
`T_c ⊇ {f ≤ c}`, then `limsup_n n^{-1/2} ℓ((x + S_v) ∩ Y_n) ≤ (sup_{x + S_v} f / (v₁ v₂))^{1/2}` for every
`v ∈ (0, ∞)²` and `x ∈ ℝ²`. -/
lemma prop32_upper_of_rational {f : Plane → ℝ} {T : ℝ → Set Plane} (hfT : ∀ (c : ℝ) x, f x ≤ c → x ∈ T c)
    {Y : ℕ → Set Plane}
    (hUω : ∀ a0 a1 b0 b1 c ε : ℚ, (a0 : ℝ) < b0 → (a1 : ℝ) < b1 → (0 : ℝ) < c → (0 : ℝ) < ε →
      ∀ᶠ n : ℕ in atTop, (longestChain (Y n ∩ (rect (pt a0 a1) (pt b0 b1) ∩ T c)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 * Real.sqrt (c * ((b0 - a0) * (b1 - a1))) + ε) * Real.sqrt n))
    {v : Plane} (hv0 : 0 < v 0) (hv1 : 0 < v 1) (x : Plane) :
    limsup (fun n : ℕ => (longestChain ((x +ᵥ ndsSimplex v) ∩ Y n) : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
      ((⨆ y ∈ x +ᵥ ndsSimplex v, ENNReal.ofReal (f y)) / ENNReal.ofReal (v 0 * v 1)) ^ (1 / 2 : ℝ) := by
  set S := x +ᵥ ndsSimplex v with hSdef
  set s := ⨆ y ∈ S, ENNReal.ofReal (f y) with hs
  have hV : 0 < v 0 * v 1 := mul_pos hv0 hv1
  rcases eq_or_ne s ⊤ with hstop | hstop
  · rw [hstop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
  have hsf : ∀ y ∈ S, f y ≤ s.toReal := fun y hy =>
    (ENNReal.ofReal_le_iff_le_toReal hstop).1 (le_iSup₂ (f := fun y (_ : y ∈ S) => ENNReal.ofReal (f y)) y hy)
  have hs0 : 0 ≤ s.toReal := ENNReal.toReal_nonneg
  have hA0 : 0 < 1 / (4 * (v 0 * v 1)) := div_pos one_pos (mul_pos (by norm_num) hV)
  have hw : 0 ≤ 1 / v 0 + 1 / v 1 := add_nonneg (one_div_nonneg.2 hv0.le) (one_div_nonneg.2 hv1.le)
  have hRHS : (s / ENNReal.ofReal (v 0 * v 1)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * Real.sqrt (s.toReal * (1 / (4 * (v 0 * v 1))))) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hstop]
    rw [← ENNReal.ofReal_div_of_pos hV,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hs0 hV.le) (by norm_num), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show s.toReal * (1 / (4 * (v 0 * v 1))) = (s.toReal / (v 0 * v 1)) / 2 ^ 2 by ring,
      Real.sqrt_div' (s.toReal / (v 0 * v 1)) (show (0 : ℝ) ≤ 2 ^ 2 by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hRHS]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hrtop
  · exact le_top
  have hr' : 2 * Real.sqrt (s.toReal * (1 / (4 * (v 0 * v 1)))) < r.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hrtop).1 hr
  obtain ⟨δ, hδ, hδr, -⟩ := exists_pos_of_continuousAt
    (h := fun δ => 2 * Real.sqrt ((s.toReal + δ) *
      (1 / (4 * (v 0 * v 1)) + 2 * δ * (1 / v 0 + 1 / v 1) + 4 * δ ^ 2)) + δ)
    (by fun_prop) (r := r.toReal) (by simpa using hr') (p := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show s.toReal < s.toReal + δ by linarith)
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn hδ
  have hc0 : (0 : ℝ) < c := lt_of_le_of_lt hs0 hc1
  set μ : ℝ := (m : ℝ) + 1 with hμdef
  have hμ : 0 < μ := by rw [hμdef]; positivity
  set d : ℝ := 1 / μ with hd
  have hd0 : 0 ≤ d := by rw [hd]; exact div_nonneg zero_le_one hμ.le
  set K : ℝ := 1 / (4 * (v 0 * v 1)) + 2 * d * (1 / v 0 + 1 / v 1) + 4 * d ^ 2 with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact add_nonneg (add_nonneg hA0.le (mul_nonneg (mul_nonneg zero_le_two hd0) hw))
      (mul_nonneg (by norm_num) (sq_nonneg d))
  -- the finitely many grid boxes `[(p₀, p₁)/μ, (q₀ + 1, q₁ + 1)/μ]` that can contain a chain of `x + S_v`
  set I0 : Finset ℤ := Finset.Icc ⌊μ * (x 0 - 1 / v 0)⌋ ⌊μ * x 0⌋ with hI0
  set I1 : Finset ℤ := Finset.Icc ⌊μ * (x 1 - 1 / v 1)⌋ ⌊μ * x 1⌋ with hI1
  set lo : ℤ → ℚ := fun p => (p : ℚ) / ((m : ℚ) + 1) with hlo
  set hi : ℤ → ℚ := fun q => ((q : ℚ) + 1) / ((m : ℚ) + 1) with hhi
  have hlo_cast : ∀ p : ℤ, ((lo p : ℚ) : ℝ) = (p : ℝ) / μ := fun p => by simp [hlo, hμdef]
  have hhi_cast : ∀ q : ℤ, ((hi q : ℚ) : ℝ) = ((q : ℝ) + 1) / μ := fun q => by simp [hhi, hμdef]
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i ∈ (I0 ×ˢ I1) ×ˢ (I0 ×ˢ I1),
      ((lo i.1.1 : ℝ) < hi i.2.1 → (lo i.1.2 : ℝ) < hi i.2.2 →
        (longestChain (Y n ∩ (rect (pt (lo i.1.1) (lo i.1.2)) (pt (hi i.2.1) (hi i.2.2)) ∩ T c)) : ℝ≥0∞) ≤
          ENNReal.ofReal ((2 * Real.sqrt (c * ((hi i.2.1 - lo i.1.1) * (hi i.2.2 - lo i.1.2))) + ε) *
            Real.sqrt n)) := by
    refine (eventually_all_finset _).2 fun i _ => ?_
    by_cases h0 : (lo i.1.1 : ℝ) < hi i.2.1
    · by_cases h1 : (lo i.1.2 : ℝ) < hi i.2.2
      · exact (hUω _ _ _ _ c ε h0 h1 hc0 hε1).mono fun n hn _ _ => hn
      · exact Eventually.of_forall fun n _ h => absurd h h1
    · exact Eventually.of_forall fun n h => absurd h h0
  have hbound : ∀ᶠ n : ℕ in atTop, (longestChain (S ∩ Y n) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * Real.sqrt (c * K) + ε) * Real.sqrt n) := by
    filter_upwards [hev] with n hn
    set β := (2 * Real.sqrt (c * K) + ε) * Real.sqrt n with hβ
    have hβ0 : 0 ≤ β := by
      rw [hβ]; exact mul_nonneg (add_nonneg (by positivity) hε1.le) (Real.sqrt_nonneg _)
    refine le_trans (ENat.toENNReal_le.2 (longestChain_le_of_forall_finset (N := ⌊β⌋₊) fun F hFS hFc => ?_)) ?_
    · rcases F.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨y, hyF, hy⟩ := exists_least_of_isChain hFc hne
      obtain ⟨z, hzF, hz⟩ := exists_greatest_of_isChain hFc hne
      have hyS : y ∈ S := (hFS hyF).1
      have hzS : z ∈ S := (hFS hzF).1
      obtain ⟨hb0, hb1, hbA⟩ := rect_bounds_of_mem_vadd_ndsSimplex hv0 hv1 hyS hzS (hz y hyF)
      have hyx := (mem_vadd_ndsSimplex_iff.1 hyS)
      have hzx := (mem_vadd_ndsSimplex_iff.1 hzS)
      obtain ⟨hly0, hly0'⟩ := floor_div_bounds hμ (y 0)
      obtain ⟨hly1, hly1'⟩ := floor_div_bounds hμ (y 1)
      obtain ⟨hhz0, hhz0'⟩ := floor_add_one_div_bounds hμ (z 0)
      obtain ⟨hhz1, hhz1'⟩ := floor_add_one_div_bounds hμ (z 1)
      have hyz0 : y 0 ≤ z 0 := (hz y hyF).1
      have hyz1 : y 1 ≤ z 1 := (hz y hyF).2
      -- the lower corner of the box: `x_i - 1/v_i ≤ y_i ≤ x_i`
      have hy0lo : x 0 - 1 / v 0 ≤ y 0 := by
        have h := mul_nonneg (sub_nonneg.2 hyx.2.1) hv1.le
        have : x 0 - y 0 ≤ 1 / v 0 := by rw [le_div_iff₀ hv0]; linarith [hyx.2.2]
        linarith
      have hy1lo : x 1 - 1 / v 1 ≤ y 1 := by
        have h := mul_nonneg (sub_nonneg.2 hyx.1) hv0.le
        have : x 1 - y 1 ≤ 1 / v 1 := by rw [le_div_iff₀ hv1]; linarith [hyx.2.2]
        linarith
      set i : (ℤ × ℤ) × (ℤ × ℤ) := ((⌊μ * y 0⌋, ⌊μ * y 1⌋), (⌊μ * z 0⌋, ⌊μ * z 1⌋)) with hidef
      have hiI : i ∈ (I0 ×ˢ I1) ×ˢ (I0 ×ˢ I1) := by
        simp only [hidef, hI0, hI1, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩⟩,
          ⟨⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩⟩⟩ <;>
          refine mul_le_mul_of_nonneg_left ?_ hμ.le <;> linarith [hyx.1, hyx.2.1, hzx.1, hzx.2.1]
      have hc0' : (lo i.1.1 : ℝ) < hi i.2.1 := by
        simp only [hidef, hlo_cast, hhi_cast]; linarith
      have hc1' : (lo i.1.2 : ℝ) < hi i.2.2 := by
        simp only [hidef, hlo_cast, hhi_cast]; linarith
      have hsub : (F : Set Plane) ⊆
          Y n ∩ (rect (pt (lo i.1.1) (lo i.1.2)) (pt (hi i.2.1) (hi i.2.2)) ∩ T c) := by
        intro c' hc'
        have hc'S := hFS hc'
        refine ⟨hc'S.2, ?_, hfT c c' ((hsf c' hc'S.1).trans hc1.le)⟩
        have h1 := hy c' hc'
        have h2 := hz c' hc'
        simp only [rect, pt_zero, pt_one, Set.mem_setOf_eq, hidef, hlo_cast, hhi_cast]
        exact ⟨by linarith [h1.1], by linarith [h2.1], by linarith [h1.2], by linarith [h2.2]⟩
      have hFl : ((F.card : ℕ∞) : ℝ≥0∞) ≤
          (longestChain (Y n ∩ (rect (pt (lo i.1.1) (lo i.1.2)) (pt (hi i.2.1) (hi i.2.2)) ∩ T c)) : ℝ≥0∞) := by
        refine ENat.toENNReal_le.2 ?_
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact le_iSup₂_of_le (F : Set Plane) hsub (le_iSup_of_le hFc le_rfl)
      -- the area of the box
      have hΔ0 : ((hi i.2.1 : ℚ) : ℝ) - lo i.1.1 ≤ z 0 - y 0 + 2 * d := by
        simp only [hidef, hlo_cast, hhi_cast]; linarith
      have hΔ1 : ((hi i.2.2 : ℚ) : ℝ) - lo i.1.2 ≤ z 1 - y 1 + 2 * d := by
        simp only [hidef, hlo_cast, hhi_cast]; linarith
      have hΔK : (((hi i.2.1 : ℚ) : ℝ) - lo i.1.1) * (((hi i.2.2 : ℚ) : ℝ) - lo i.1.2) ≤ K := by
        calc (((hi i.2.1 : ℚ) : ℝ) - lo i.1.1) * (((hi i.2.2 : ℚ) : ℝ) - lo i.1.2)
            ≤ (z 0 - y 0 + 2 * d) * (z 1 - y 1 + 2 * d) :=
              mul_le_mul hΔ0 hΔ1 (by linarith) (by linarith)
          _ = (z 0 - y 0) * (z 1 - y 1) + 2 * d * ((z 0 - y 0) + (z 1 - y 1)) + 4 * d ^ 2 := by ring
          _ ≤ K := by
              have := mul_le_mul_of_nonneg_left (add_le_add hb0 hb1) (mul_nonneg zero_le_two hd0)
              rw [hK]; linarith
      have hboxβ : (2 * Real.sqrt (c * ((((hi i.2.1 : ℚ) : ℝ) - lo i.1.1) * (((hi i.2.2 : ℚ) : ℝ) - lo i.1.2))) +
          ε) * Real.sqrt n ≤ β := by
        have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΔK hc0.le)
        rw [hβ]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hF : ((F.card : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal β :=
        hFl.trans ((hn i hiI hc0' hc1').trans (ENNReal.ofReal_le_ofReal hboxβ))
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hβ0] at hF
      exact_mod_cast Nat.le_floor hF
    · rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le hβ0)
  refine (limsup_div_sqrt_le (add_nonneg (by positivity) hε1.le) hbound).trans ?_
  rw [← ENNReal.ofReal_toReal hrtop]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδr.le)
  have hdδ : d ≤ δ := hm.le
  have hKle : K ≤ 1 / (4 * (v 0 * v 1)) + 2 * δ * (1 / v 0 + 1 / v 1) + 4 * δ ^ 2 := by
    rw [hK]
    nlinarith [mul_le_mul_of_nonneg_right hdδ hw, mul_le_mul hdδ hdδ hd0 hδ.le]
  have h1 : Real.sqrt (c * K) ≤
      Real.sqrt ((s.toReal + δ) * (1 / (4 * (v 0 * v 1)) + 2 * δ * (1 / v 0 + 1 / v 1) + 4 * δ ^ 2)) :=
    Real.sqrt_le_sqrt (mul_le_mul hc2.le hKle hK0 (by linarith))
  have key : 2 * Real.sqrt (c * K) + ε ≤ 2 * Real.sqrt ((s.toReal + δ) *
      (1 / (4 * (v 0 * v 1)) + 2 * δ * (1 / v 0 + 1 / v 1) + 4 * δ ^ 2)) + δ := by linarith
  exact key

/-! ## The event of probability one -/

/-- The **countably many fixed-set upper bounds** of `Prop31FixedSetUpperStep` hold on one event: for a measurable
version `g` of `f` and a measurable null set `N₀ ⊇ {f ≠ g}`, the measurable sets `T_c = {g ≤ c} ∪ N₀ ⊇ {f ≤ c}`
satisfy `f ≤ c` a.e. on `T_c`, so almost surely, for every box `R` with rational corners and rational `c, ε > 0`,
`ℓ(X_{nf} ∩ R ∩ T_c) ≤ (2 √(c |R|) + ε) √n` for all large `n` (as in `prop31_of_steps`). -/
lemma exists_rational_upper_event (hU : Prop31FixedSetUpperStep.{u}) {f : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfL : ∀ K : Set Plane, IsCompact K → MemLp f ⊤ (volume.restrict K))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Set Plane}
    (hX : ∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity Set.univ fun x => (n : ℝ) * f x)) :
    ∃ T : ℝ → Set Plane, (∀ (c : ℝ) x, f x ≤ c → x ∈ T c) ∧
      ∀ᵐ ω ∂P, ∀ a0 a1 b0 b1 c ε : ℚ, (a0 : ℝ) < b0 → (a1 : ℝ) < b1 → (0 : ℝ) < c → (0 : ℝ) < ε →
        ∀ᶠ n : ℕ in atTop, (longestChain (X n ω ∩ (rect (pt a0 a1) (pt b0 b1) ∩ T c)) : ℝ≥0∞) ≤
          ENNReal.ofReal ((2 * Real.sqrt (c * ((b0 - a0) * (b1 - a1))) + ε) * Real.sqrt n) := by
  have hfae : AEStronglyMeasurable f volume := by
    have h := (aestronglyMeasurable_iUnion_iff (μ := (volume : Measure Plane))
      (s := fun m : ℕ => Metric.closedBall (0 : Plane) m)).2
      fun m => (hfL _ (isCompact_closedBall 0 m)).aestronglyMeasurable
    rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h
  set g := hfae.mk f
  have hg : Measurable g := hfae.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[volume] g := hfae.ae_eq_mk
  set N0 := toMeasurable volume {x | f x ≠ g x}
  have hN0m : MeasurableSet N0 := measurableSet_toMeasurable _ _
  have hN0 : volume N0 = 0 := by rw [measure_toMeasurable]; exact hfg
  have hN0sub : ∀ x, x ∉ N0 → f x = g x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  set T : ℝ → Set Plane := fun c => {x | g x ≤ c} ∪ N0 with hTdef
  have hTm : ∀ c, MeasurableSet (T c) := fun c => (measurableSet_le hg measurable_const).union hN0m
  have hfT : ∀ (c : ℝ) x, f x ≤ c → x ∈ T c := by
    intro c x hx
    by_cases hxN : x ∈ N0
    · exact Or.inr hxN
    · exact Or.inl (show g x ≤ c by rw [← hN0sub x hxN]; exact hx)
  have hTae : ∀ (c : ℝ) (S : Set Plane), MeasurableSet S → S ⊆ T c → ∀ᵐ x ∂volume.restrict S, f x ≤ c := by
    intro c S hS hST
    have h1 : ∀ᵐ x ∂volume.restrict S, x ∉ N0 := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN0)
    filter_upwards [h1, ae_restrict_mem hS] with x hx hxS
    rcases hST hxS with hgx | hN
    · rw [hN0sub x hx]; exact hgx
    · exact absurd hN hx
  refine ⟨T, hfT, ?_⟩
  simp only [ae_all_iff, eventually_imp_distrib_left]
  intro a0 a1 b0 b1 c ε h0 h1 hc hε
  have hS : MeasurableSet (rect (pt a0 a1) (pt b0 b1) ∩ T c) :=
    (isClosed_rect _ _).measurableSet.inter (hTm c)
  simpa only [pt_zero, pt_one] using hU f hf0 hfL Ω P X hX (pt a0 a1) (pt b0 b1) c ε (by simpa using h0)
    (by simpa using h1) hc hε _ hS Set.inter_subset_left (hTae c _ hS Set.inter_subset_right)

/-- **Proposition 3.2** (`prop:nds-consistency`; statement
`Prop32NDSConsistencyStmt`: every `f ∈ L^∞_loc`, every coupling of the `X_{nf}`, all `v ∈ (0, ∞)²` and `x ∈ ℝ²` on
one event), from the fixed-set upper bound of Proposition 3.1 (`Prop31FixedSetUpperStep`): on the event of
`exists_rational_upper_event`, every simplex is handled deterministically by `prop32_upper_of_rational`. -/
theorem prop32_of_steps (hU : Prop31FixedSetUpperStep.{u}) : Prop32NDSConsistencyStmt.{u} := by
  intro f hf0 hfL Ω _ P _ X hX
  obtain ⟨T, hfT, hUp⟩ := exists_rational_upper_event hU hf0 hfL hX
  filter_upwards [hUp] with ω hUω
  intro v hv0 hv1 x
  exact prop32_upper_of_rational hfT (Y := fun n => X n ω) hUω hv0 hv1 x

end ParetoPeeling
