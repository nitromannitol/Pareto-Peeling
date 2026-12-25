import ParetoPeeling.Steps.Corrected.ConstantConvexDirichlet
import ParetoPeeling.Proofs.Sec4.Lemma43Printed
import ParetoPeeling.Statements.Thm11OnePair

/-! # Non-vacuity of the constant-convex theorem -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The ℓ¹ norm, open square, and unit density satisfy every hypothesis of the
constant-density convex-domain theorem. -/
theorem constantConvex_ellOne_openSquare_hypotheses :
    Lemma23Counterexample.ellOne.HasBoundaryFacet ∧ IsOpen openSquare ∧
    Bornology.IsBounded openSquare ∧
    IsParetoEfficient Lemma23Counterexample.ellOne openSquare ∧
    IsCompatible Lemma23Counterexample.ellOne openSquare ∧
    IsAdmissibleDensity openSquare (fun _ => 1) ∧ openSquare.Nonempty ∧
    Convex ℝ openSquare ∧ (∃ c : ℝ, 0 < c ∧ ∀ x ∈ openSquare, (1 : ℝ) = c) := by
  have hPE : IsParetoEfficient Lemma23Counterexample.ellOne openSquare :=
    lemma41 thm21 _ _ isOpen_openSquare isBounded_openSquare convex_openSquare
  refine ⟨?_, isOpen_openSquare, isBounded_openSquare, hPE, ?_,
    isAdmissibleDensity_one, ?_, convex_openSquare, ⟨1, zero_lt_one, by simp⟩⟩
  · exact PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.mpr
      ⟨pt 1 1, Lemma43Printed.mem_cornerSet_ellOne (by norm_num) (by norm_num)⟩
  · exact prop45 thm21 _ _ Lemma43Printed.isPolyhedral_ellOne
      isBounded_openSquare isOpen_openSquare hPE
  · exact ⟨0, by simp [openSquare]⟩

/-- The norm of Proposition 4.6 has exactly one opposite pair of corners. -/
theorem counterexampleNorm_cornerSet_one_pair :
    ∃ p ∈ counterexampleNorm.cornerSet, counterexampleNorm.cornerSet = {p, -p} := by
  have hsub : ∀ p ∈ counterexampleNorm.cornerSet,
      p = pt (Real.sqrt 2) 0 ∨ p = -pt (Real.sqrt 2) 0 := by
    intro p hp
    obtain ⟨α, β, a, b, _, _, _, _, hφa, hφb, hap, hbp, hab, hm⟩ :=
      counterexample_flatBasis_points (PlanarNorm.isFlatConeBasis_flatW_flatV hp)
    obtain ⟨h0eq, hs⟩ := counterexample_midpoint hab hφa.le hφb.le hm
    have h1ne : a 1 ≠ b 1 := fun h => hab (plane_ext_iff.mpr ⟨h0eq, h⟩)
    rw [inner_eq_coord] at hap hbp
    have hp1 : p 1 = 0 := by
      have : (a 1 - b 1) * p 1 = 0 := by rw [h0eq] at hap; linear_combination hap - hbp
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) h1ne
      · exact h
    rw [hp1, mul_zero, add_zero] at hap
    have ha2 : a 0 ^ 2 = 1 / 2 := by linarith
    have hprod : (a 0 * p 0) ^ 2 = 1 := by rw [hap]; norm_num
    rw [mul_pow, ha2] at hprod
    have hp0sq : p 0 ^ 2 = 2 := by linarith
    have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp0 : p 0 = Real.sqrt 2 ∨ p 0 = -Real.sqrt 2 := sq_eq_sq_iff_eq_or_eq_neg.mp (hp0sq.trans hr2.symm)
    rcases hp0 with hp0 | hp0
    · left; apply plane_ext_iff.mpr; simp [hp0, hp1]
    · right; apply plane_ext_iff.mpr; simp [hp0, hp1]
  obtain ⟨q, hq⟩ := PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.mp
    hasBoundaryFacet_counterexampleNorm
  have hp : pt (Real.sqrt 2) 0 ∈ counterexampleNorm.cornerSet := by
    rcases hsub q hq with he | he
    · simpa [he] using hq
    · have hn := PlanarNorm.neg_mem_cornerSet_iff.mpr hq
      simpa [he] using hn
  refine ⟨_, hp, Set.Subset.antisymm ?_ ?_⟩
  · intro q hq
    rcases hsub q hq with he | he <;> simp [he]
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact hp
    · exact PlanarNorm.neg_mem_cornerSet_iff.mpr hp

/-- The open diamond, adapted to the two flat cones of the strip norm. -/
def onePairDiamond : Set Plane := {x | |x 0| + |x 1| < 1}

lemma isOpen_onePairDiamond : IsOpen onePairDiamond := by
  exact isOpen_lt (((EuclideanSpace.proj (0 : Fin 2)).continuous.abs).add
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.abs)) continuous_const

lemma isBounded_onePairDiamond : Bornology.IsBounded onePairDiamond := by
  apply isBounded_openSquare.subset
  intro x hx
  have h0 : |x 0| < 1 := by dsimp [onePairDiamond] at hx; linarith [abs_nonneg (x 1)]
  have h1 : |x 1| < 1 := by dsimp [onePairDiamond] at hx; linarith [abs_nonneg (x 0)]
  exact ⟨abs_lt.mp h0, abs_lt.mp h1⟩

lemma convex_onePairDiamond : Convex ℝ onePairDiamond := by
  intro x hx y hy a b ha hb hab
  dsimp [onePairDiamond] at hx hy ⊢
  have h0 := abs_add_le (a * x 0) (b * y 0)
  have h1 := abs_add_le (a * x 1) (b * y 1)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
  have hax : a * (|x 0| + |x 1|) ≤ a := by nlinarith
  have hby : b * (|y 0| + |y 1|) ≤ b := by nlinarith
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst b
    simp only [zero_mul, zero_add, one_mul, hy]
  · have hax' : a * (|x 0| + |x 1|) < a := by nlinarith
    nlinarith

/-- Each flat cone of the strip norm points either up or down inside the
closed 45-degree cone. -/
lemma counterexampleNorm_flatCone_vertical {p : Plane} (hp : p ∈ counterexampleNorm.cornerSet) :
    (∀ q ∈ counterexampleNorm.flatCone p, |q 0| ≤ q 1) ∨
    (∀ q ∈ counterexampleNorm.flatCone p, |q 0| ≤ -q 1) := by
  obtain ⟨s, t, α, β, hα, hβ, hs, ht, hv, hw⟩ :=
    prop46FlatBasisStep_holds p _ _ (PlanarNorm.isFlatConeBasis_flatW_flatV hp)
  have habs : |s| = |t| := by
    nlinarith [sq_abs s, sq_abs t, abs_nonneg s, abs_nonneg t]
  have hst : -|t| ≤ s ∧ s ≤ |t| := by rw [← habs]; exact abs_le.mp (le_refl _)
  rcases le_total 0 t with htpos | htneg
  · left
    intro q hq
    obtain ⟨c, d, hc, hd, hq⟩ := hq
    rw [hw, hv] at hq
    have hA : 0 ≤ c * β := mul_nonneg hc hβ.le
    have hB : 0 ≤ d * α := mul_nonneg hd hα.le
    have ht1 : 0 ≤ t + s := by rw [abs_of_nonneg htpos] at hst; linarith [hst.1]
    have ht2 : 0 ≤ t - s := by rw [abs_of_nonneg htpos] at hst; linarith [hst.2]
    apply abs_le.mpr
    constructor
    · have h := mul_nonneg hA ht2
      have h' := mul_nonneg hB ht1
      rw [hq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      nlinarith
    · have h := mul_nonneg hA ht1
      have h' := mul_nonneg hB ht2
      rw [hq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      nlinarith
  · right
    intro q hq
    obtain ⟨c, d, hc, hd, hq⟩ := hq
    rw [hw, hv] at hq
    have hA : 0 ≤ c * β := mul_nonneg hc hβ.le
    have hB : 0 ≤ d * α := mul_nonneg hd hα.le
    have ht1 : 0 ≤ -t + s := by rw [abs_of_nonpos htneg] at hst; linarith [hst.1]
    have ht2 : 0 ≤ -t - s := by rw [abs_of_nonpos htneg] at hst; linarith [hst.2]
    apply abs_le.mpr
    constructor
    · have h := mul_nonneg hA ht2
      have h' := mul_nonneg hB ht1
      rw [hq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      nlinarith
    · have h := mul_nonneg hA ht1
      have h' := mul_nonneg hB ht2
      rw [hq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      nlinarith

lemma counterexampleNorm_up_down_corners :
    (∃ p ∈ counterexampleNorm.cornerSet, ∀ q ∈ counterexampleNorm.flatCone p, |q 0| ≤ q 1) ∧
    (∃ p ∈ counterexampleNorm.cornerSet, ∀ q ∈ counterexampleNorm.flatCone p, |q 0| ≤ -q 1) := by
  obtain ⟨p, hp⟩ := PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.mp
    hasBoundaryFacet_counterexampleNorm
  have hn : -p ∈ counterexampleNorm.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
  rcases counterexampleNorm_flatCone_vertical hp with hup | hdown
  · refine ⟨⟨p, hp, hup⟩, -p, hn, ?_⟩
    intro q hq
    rw [PlanarNorm.flatCone_neg, Set.mem_neg] at hq
    have h := hup (-q) hq
    simpa using h
  · refine ⟨⟨-p, hn, ?_⟩, p, hp, hdown⟩
    intro q hq
    rw [PlanarNorm.flatCone_neg, Set.mem_neg] at hq
    have h := hdown (-q) hq
    simpa using h

/-- A strict supporting halfspace containing a flat cone gives compatibility
at the specified boundary point. -/
lemma compatible_at_of_strict_halfspace {φ : PlanarNorm} {U : Set Plane} (hU : IsOpen U)
    {x n p : Plane} (hx : x ∈ frontier U) (hp : p ∈ φ.cornerSet)
    (hsupport : ∀ y ∈ U, ⟪n, y⟫_ℝ < ⟪n, x⟫_ℝ)
    (hcone : φ.flatCone p ⊆ halfspace n) :
    ∃ Q ∈ supportingCones U x, ∃ p ∈ φ.cornerSet, φ.flatCone p ⊆ Q := by
  refine ⟨halfspace n, ⟨isConvexCone_halfspace n, ?_, ?_⟩, p, hp, hcone⟩
  · exact ⟨⟨0, (isConvexCone_halfspace n).2.1, by simp⟩, frontier_subset_closure hx⟩
  · rintro y ⟨hyQ, hycl⟩
    rw [hU.frontier_eq]
    refine ⟨hycl, fun hy => ?_⟩
    have hsub := mem_vadd_set_iff_sub_mem.mp hyQ
    have h := hsupport y hy
    change 0 ≤ ⟪n, y - x⟫_ℝ at hsub
    rw [inner_sub_right] at hsub
    linarith

/-- The open diamond is compatible with the strip norm. -/
theorem counterexampleNorm_onePairDiamond_compatible : IsCompatible counterexampleNorm onePairDiamond := by
  intro x hx
  have hc0 : Continuous (fun x : Plane => x 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : Plane => x 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hcl : closure onePairDiamond ⊆ {y : Plane | |y 0| + |y 1| ≤ 1} := by
    apply closure_minimal
    · intro y hy
      change |y 0| + |y 1| < 1 at hy
      exact le_of_lt hy
    · exact isClosed_le (hc0.abs.add hc1.abs) continuous_const
  have hxle : |x 0| + |x 1| ≤ 1 := hcl (frontier_subset_closure hx)
  have hxnot : x ∉ onePairDiamond := (isOpen_onePairDiamond.frontier_eq ▸ hx).2
  have hxeq : |x 0| + |x 1| = 1 := by
    have : ¬ |x 0| + |x 1| < 1 := hxnot
    linarith
  let σ : ℝ := if 0 ≤ x 0 then 1 else -1
  have hσ : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσx : σ * x 0 = |x 0| := by
    dsimp [σ]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hbound (z : ℝ) : σ * z ≤ |z| := by
    calc σ * z ≤ |σ * z| := le_abs_self _
      _ = |z| := by rw [abs_mul, hσ, one_mul]
  have hlower (z : ℝ) : -|z| ≤ σ * z := by
    have h := neg_le_abs (σ * z)
    rw [abs_mul, hσ, one_mul] at h
    linarith
  obtain ⟨⟨pu, hpu, hcu⟩, ⟨pd, hpd, hcd⟩⟩ := counterexampleNorm_up_down_corners
  by_cases hx1 : 0 ≤ x 1
  · apply compatible_at_of_strict_halfspace isOpen_onePairDiamond hx hpu
      (n := pt σ 1)
    · intro y hy
      have hy' : |y 0| + |y 1| < 1 := hy
      simp only [inner_eq_coord, pt_zero, pt_one, one_mul]
      rw [← abs_of_nonneg hx1, hσx, hxeq]
      linarith [hbound (y 0), le_abs_self (y 1)]
    · intro q hq
      have hq' := hcu q hq
      change 0 ≤ ⟪pt σ 1, q⟫_ℝ
      simp only [inner_eq_coord, pt_zero, pt_one, one_mul]
      linarith [hlower (q 0)]
  · have hx1' : x 1 < 0 := lt_of_not_ge hx1
    apply compatible_at_of_strict_halfspace isOpen_onePairDiamond hx hpd
      (n := pt σ (-1))
    · intro y hy
      have hy' : |y 0| + |y 1| < 1 := hy
      simp only [inner_eq_coord, pt_zero, pt_one, neg_one_mul]
      rw [← abs_of_neg hx1', hσx, hxeq]
      linarith [hbound (y 0), neg_le_abs (y 1)]
    · intro q hq
      have hq' := hcd q hq
      change 0 ≤ ⟪pt σ (-1), q⟫_ℝ
      simp only [inner_eq_coord, pt_zero, pt_one, neg_one_mul]
      linarith [hlower (q 0)]

/-- The strip norm, open diamond, and unit density satisfy every hypothesis
of the one-pair theorem, with a nonempty domain. -/
theorem onePair_stripNorm_diamond_hypotheses :
    counterexampleNorm.HasBoundaryFacet ∧
    (∃ p ∈ counterexampleNorm.cornerSet, counterexampleNorm.cornerSet = {p, -p}) ∧
    IsOpen onePairDiamond ∧ Bornology.IsBounded onePairDiamond ∧
    IsParetoEfficient counterexampleNorm onePairDiamond ∧
    IsCompatible counterexampleNorm onePairDiamond ∧
    IsAdmissibleDensity onePairDiamond (fun _ => 1) ∧ onePairDiamond.Nonempty := by
  refine ⟨hasBoundaryFacet_counterexampleNorm, counterexampleNorm_cornerSet_one_pair,
    isOpen_onePairDiamond, isBounded_onePairDiamond, ?_,
    counterexampleNorm_onePairDiamond_compatible, ?_, ?_⟩
  · exact lemma41 thm21 _ _ isOpen_onePairDiamond isBounded_onePairDiamond convex_onePairDiamond
  · exact ⟨⟨1, fun _ _ => le_rfl⟩, fun _ _ => one_pos, continuousOn_const⟩
  · exact ⟨0, by simp [onePairDiamond]⟩

end ParetoPeeling
