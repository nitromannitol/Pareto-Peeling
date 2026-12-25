import ParetoPeeling.Steps.Sec6.Lemma61

/-! # Lemma 6.1: the Legendre transform of `h(a, b) = -√(ab)`

Proofs of the steps of `ParetoPeeling.Steps.Sec6.Lemma61` and

* `lemma61 : Lemma61LegendreConvexStmt` — Lemma 6.1 (`lemma:legendre-convex`),
  whose proof is "left to the interested reader".

Convexity: for `a, b ≥ 0`, `λ, μ ≥ 0` and `α = √x₁, β = √x₂, α' = √x₁', β' = √x₂'`,
`(λ α β + μ α' β')² ≤ (λ α² + μ α'²) (λ β² + μ β'²)` (the difference is `λ μ (α β' - α' β)²`), i.e. the geometric
mean is concave. The transform: the arithmetic-geometric mean inequality `(ca + db)² ≥ 4 cd ab ≥ ab` for
`c, d ≤ 0`, `cd ≥ 1/4`, and explicit rays otherwise.
-/

open Set

namespace ParetoPeeling

lemma legendreH_le_coe_iff (x : Plane) (t : ℝ) :
    legendreH x ≤ (t : EReal) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ -Real.sqrt (x 0 * x 1) ≤ t := by
  unfold legendreH
  split_ifs with h
  · rw [EReal.coe_le_coe_iff]; tauto
  · simp only [top_le_iff, EReal.coe_ne_top, false_iff]; tauto

/-- Concavity of the geometric mean: `λ √(ab) + μ √(a'b') ≤ √((λa + μa')(λb + μb'))` on `[0, ∞)²`. -/
lemma smul_sqrt_add_smul_sqrt_le {a b a' b' l m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hl : 0 ≤ l) (hm : 0 ≤ m) :
    l * Real.sqrt (a * b) + m * Real.sqrt (a' * b') ≤ Real.sqrt ((l * a + m * a') * (l * b + m * b')) := by
  obtain ⟨α, hα, rfl⟩ : ∃ α, 0 ≤ α ∧ α ^ 2 = a := ⟨Real.sqrt a, Real.sqrt_nonneg _, Real.sq_sqrt ha⟩
  obtain ⟨β, hβ, rfl⟩ : ∃ β, 0 ≤ β ∧ β ^ 2 = b := ⟨Real.sqrt b, Real.sqrt_nonneg _, Real.sq_sqrt hb⟩
  obtain ⟨α', hα', rfl⟩ : ∃ α, 0 ≤ α ∧ α ^ 2 = a' := ⟨Real.sqrt a', Real.sqrt_nonneg _, Real.sq_sqrt ha'⟩
  obtain ⟨β', hβ', rfl⟩ : ∃ β, 0 ≤ β ∧ β ^ 2 = b' := ⟨Real.sqrt b', Real.sqrt_nonneg _, Real.sq_sqrt hb'⟩
  have e1 : Real.sqrt (α ^ 2 * β ^ 2) = α * β := by
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hα hβ)]
  have e2 : Real.sqrt (α' ^ 2 * β' ^ 2) = α' * β' := by
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hα' hβ')]
  rw [e1, e2]
  have hL : 0 ≤ l * (α * β) + m * (α' * β') := by positivity
  rw [← Real.sqrt_sq hL]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg (mul_nonneg hl hm) (sq_nonneg (α * β' - α' * β))]

theorem lemma61EpigraphConvexStep_holds : Lemma61EpigraphConvexStep := by
  intro q hq q' hq' l m hl hm _
  simp only [Set.mem_setOf_eq, legendreH_le_coe_iff] at hq hq' ⊢
  obtain ⟨h0, h1, h2⟩ := hq
  obtain ⟨h0', h1', h2'⟩ := hq'
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  refine ⟨by positivity, by positivity, ?_⟩
  have key := smul_sqrt_add_smul_sqrt_le h0 h1 h0' h1' hl hm
  nlinarith [key]

/-- The term of the supremum `eq:legendre-rep` at a point of `[0, ∞)²`. -/
lemma legendre_term_of_nonneg (ξ x : Plane) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) :
    ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : EReal) - legendreH x =
      ((ξ 0 * x 0 + ξ 1 * x 1 + Real.sqrt (x 0 * x 1) : ℝ) : EReal) := by
  unfold legendreH
  rw [if_pos ⟨h0, h1⟩, ← EReal.coe_sub, sub_neg_eq_add]

/-- The term of the supremum `eq:legendre-rep` off `[0, ∞)²` is `-∞`. -/
lemma legendre_term_of_not_nonneg (ξ x : Plane) (h : ¬ (0 ≤ x 0 ∧ 0 ≤ x 1)) :
    ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : EReal) - legendreH x = ⊥ := by
  unfold legendreH
  rw [if_neg h]
  exact EReal.sub_top _

/-- AM-GM: for `c, d ≤ 0` with `cd ≥ 1/4` and `a, b ≥ 0`, `ca + db + √(ab) ≤ 0`. -/
lemma mul_add_mul_add_sqrt_nonpos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : d ≤ 0)
    (hcd : 1 / 4 ≤ c * d) : c * a + d * b + Real.sqrt (a * b) ≤ 0 := by
  set s := Real.sqrt (a * b) with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have h4 : 0 ≤ 4 * (c * d) - 1 := by linarith
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have h1 : s ^ 2 ≤ (c * a + d * b) ^ 2 := by
    nlinarith [sq_nonneg (c * a - d * b), mul_nonneg h4 hab]
  have hca : c * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc ha
  have hdb : d * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd hb
  nlinarith

theorem lemma61TransformZeroStep_holds : Lemma61TransformZeroStep := by
  intro ξ hc hd hcd
  have hcd' : 1 / 4 ≤ ξ 0 * ξ 1 := by
    rwa [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hc hd)] at hcd
  apply le_antisymm
  · refine iSup_le fun x => ?_
    by_cases hx : 0 ≤ x 0 ∧ 0 ≤ x 1
    · rw [legendre_term_of_nonneg ξ x hx.1 hx.2, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact mul_add_mul_add_sqrt_nonpos hx.1 hx.2 hc hd hcd'
    · rw [legendre_term_of_not_nonneg ξ x hx]
      exact bot_le
  · refine le_iSup_of_le 0 ?_
    rw [legendre_term_of_nonneg ξ 0 le_rfl le_rfl]
    simp

/-- Unboundedness of `(a, b) ↦ ca + db + √(ab)` on `[0, ∞)²` when not (`c, d ≤ 0` and `|cd| ≥ 1/4`). -/
lemma exists_lt_mul_add_mul_add_sqrt {c d : ℝ} (h : ¬ (c ≤ 0 ∧ d ≤ 0 ∧ 1 / 4 ≤ |c * d|)) (M : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ M < c * a + d * b + Real.sqrt (a * b) := by
  by_cases hc : 0 < c
  · refine ⟨(|M| + 1) / c, 0, by positivity, le_rfl, ?_⟩
    rw [mul_div_cancel₀ _ hc.ne', mul_zero, mul_zero, Real.sqrt_zero]
    linarith [le_abs_self M]
  by_cases hd : 0 < d
  · refine ⟨0, (|M| + 1) / d, le_rfl, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ hd.ne', mul_zero, zero_mul, Real.sqrt_zero]
    linarith [le_abs_self M]
  push Not at hc hd
  have hcd : c * d < 1 / 4 := by
    have h' : ¬ 1 / 4 ≤ |c * d| := fun h' => h ⟨hc, hd, h'⟩
    rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hc hd)] at h'
    linarith
  -- a slope `s ≥ 0` with `κ = c + d s² + s > 0`
  obtain ⟨s, hs, hκ⟩ : ∃ s : ℝ, 0 ≤ s ∧ 0 < c + d * s ^ 2 + s := by
    rcases hd.lt_or_eq with hd' | hd'
    · refine ⟨-1 / (2 * d), div_nonneg_of_nonpos (by norm_num) (by linarith), ?_⟩
      have hd0 : d ≠ 0 := hd'.ne
      have e : c + d * (-1 / (2 * d)) ^ 2 + -1 / (2 * d) = (4 * c * d - 1) / (4 * d) := by
        field_simp
        ring
      rw [e]
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · refine ⟨1 - c, by linarith, ?_⟩
      rw [hd']; linarith
  set κ := c + d * s ^ 2 + s
  set t := (|M| + 1) / κ
  have ht : 0 ≤ t := by positivity
  refine ⟨t, s ^ 2 * t, ht, by positivity, ?_⟩
  have e : Real.sqrt (t * (s ^ 2 * t)) = s * t := by
    rw [show t * (s ^ 2 * t) = (s * t) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hs ht)]
  rw [e, show c * t + d * (s ^ 2 * t) + s * t = κ * t by ring, mul_div_cancel₀ _ hκ.ne']
  linarith [le_abs_self M]

theorem lemma61TransformTopStep_holds : Lemma61TransformTopStep := by
  intro ξ h
  refine iSup_eq_top.2 fun b hb => ?_
  obtain ⟨M, hbM, -⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  obtain ⟨a, b', ha, hb', hlt⟩ := exists_lt_mul_add_mul_add_sqrt h M
  refine ⟨pt a b', ?_⟩
  rw [legendre_term_of_nonneg ξ (pt a b') (by simpa using ha) (by simpa using hb')]
  simp only [pt_zero, pt_one]
  exact hbM.trans (EReal.coe_lt_coe_iff.2 hlt)

/-- **Lemma 6.1** (`lemma:legendre-convex`). -/
theorem lemma61 : Lemma61LegendreConvexStmt :=
  lemma61_of_steps lemma61EpigraphConvexStep_holds lemma61TransformZeroStep_holds
    lemma61TransformTopStep_holds

end ParetoPeeling
