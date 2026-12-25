import ParetoPeeling.Steps.Sec4.Prop43Refutation
import ParetoPeeling.Infra.NormGeometry
import ParetoPeeling.Proofs.Sec2.Duality
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Proofs.Sec4.Geometry
import ParetoPeeling.Proofs.Sec6.ConeReduction
import ParetoPeeling.Proofs.Sec7.BoxGrowth
import ParetoPeeling.Proofs.Sec1.Realization
import ParetoPeeling.Proofs.Sec4.Prop43RefutationProb

/-! # Proposition 4.3 and Theorem 1.1 are false: proofs of the steps

Proofs of the steps of `ParetoPeeling.Steps.Sec4.Prop43Refutation`, deterministic steps first.

* `prop43RefQuadrantHullStep_holds` (F1): for the `ℓ¹` norm and finite `B`, `x ∈ int 𝒫(B)` iff `B` meets the four open
  quadrants at `x`. "If": near `x` the four points stay in the four open quadrants, and for `y ≠ x'` the point of the
  quadrant opposite to the direction `y - x'` is strictly closer to `x'` than to `y` (`mem_interior_paretoHull_of_quadrants`).
  "Only if": at `x' = x - (ε/2)(s₀, s₁) ∈ 𝒫(B)` the point `y = x' + t (s₀, s₁)` (with `t > 0` below the finitely many
  positive gaps) is at least as close to every point of `B` as `x'` unless `B` meets the closed quadrant of signs
  `(-s₀, -s₁)` at `x'`, which lies in the open quadrant at `x` (`exists_mem_quadrant`).
* `prop43RefTouchingStep_holds` (the touching argument): the maximum of the upper semicontinuous `w - ψ` on the compact ball
  `B` is attained at an interior point (`|x₁|² ≤ 1/200`), where `ψ + max_B (w - ψ)` touches `w` from above and
  `H(Dψ(x₁)) ≥ κ² (1/2 + 2 x₁₁)(1/2 + 2 x₁₂) > κ²/10`.
* `prop43RefDensityStep_holds`: the density is continuous, `λ η₀ ≤ f ≤ 1`, and `f = λ η₀` on `B`.
-/

open MeasureTheory Filter Set Topology
open scoped Pointwise InnerProductSpace

namespace ParetoPeeling

namespace Prop43Refutation

universe u

open Lemma23Counterexample (ellOne ellOne_apply)

/-! ## Elementary inequalities -/

lemma abs_sub_mul_le {s d t : ℝ} (hs : s * s = 1) (ht : 0 ≤ t) : |d - s * t| ≤ |d| + t := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · exact abs_le.2 ⟨by linarith [neg_abs_le d], by linarith [le_abs_self d]⟩
  · exact abs_le.2 ⟨by linarith [neg_abs_le d], by linarith [le_abs_self d]⟩

lemma abs_sub_mul_eq {s d t : ℝ} (hs : s * s = 1) (hpos : 0 < s * d) (hle : t ≤ s * d) :
    |d - s * t| = |d| - t := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · rw [one_mul] at hpos hle
    rw [one_mul, abs_of_nonneg (by linarith), abs_of_pos hpos]
  · have hd : d < 0 := by linarith
    rw [abs_of_nonpos (by linarith), abs_of_neg hd]
    ring

lemma eventually_le_of_pos (u : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < u → t ≤ u := by
  by_cases hu : 0 < u
  · filter_upwards [eventually_le_nhds hu] with t ht _ using ht
  · exact Filter.Eventually.of_forall fun t h => absurd h hu

/-! ## (F1): the interior of the `ℓ¹` Pareto hull -/

/-- (F1), "if": a point whose four open quadrants meet `B` is in `int 𝒫(B)` for `φ = ℓ¹`. -/
lemma mem_interior_paretoHull_of_quadrants {B : Set Plane} {x aUL aUR aLL aLR : Plane}
    (hUL : aUL ∈ B ∩ openUL x) (hUR : aUR ∈ B ∩ openUR x) (hLL : aLL ∈ B ∩ openLL x)
    (hLR : aLR ∈ B ∩ openLR x) : x ∈ interior (paretoHull ellOne B) := by
  have c0 : Continuous fun z : Plane => z 0 := by fun_prop
  have c1 : Continuous fun z : Plane => z 1 := by fun_prop
  set V : Set Plane := {y | aUL ∈ openUL y ∧ aUR ∈ openUR y ∧ aLL ∈ openLL y ∧ aLR ∈ openLR y} with hV
  have hVo : IsOpen V :=
    ((isOpen_lt continuous_const c0).inter (isOpen_lt c1 continuous_const)).inter
      (((isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const)).inter
        (((isOpen_lt continuous_const c0).inter (isOpen_lt continuous_const c1)).inter
          ((isOpen_lt c0 continuous_const).inter (isOpen_lt continuous_const c1))))
  have hxV : x ∈ V := ⟨hUL.2, hUR.2, hLL.2, hLR.2⟩
  refine mem_interior.2 ⟨V, fun y hy => ?_, hVo, hxV⟩
  obtain ⟨h1, h2, h3, h4⟩ := hy
  simp only [paretoHull, Set.mem_setOf_eq]
  intro z hz
  have hne : z 0 ≠ y 0 ∨ z 1 ≠ y 1 := by
    by_contra h
    push Not at h
    exact hz (plane_ext_iff.2 h)
  simp only [ellOne_apply, PiLp.sub_apply]
  by_cases d0 : y 0 ≤ z 0 <;> by_cases d1 : y 1 ≤ z 1
  · refine ⟨aLL, hLL.1, ?_⟩
    rw [abs_of_neg (show aLL 0 - y 0 < 0 by linarith [h3.1]),
      abs_of_neg (show aLL 1 - y 1 < 0 by linarith [h3.2]),
      abs_of_neg (show aLL 0 - z 0 < 0 by linarith [h3.1]),
      abs_of_neg (show aLL 1 - z 1 < 0 by linarith [h3.2])]
    rcases hne with h | h
    · have := lt_of_le_of_ne d0 (Ne.symm h); linarith
    · have := lt_of_le_of_ne d1 (Ne.symm h); linarith
  · push Not at d1
    refine ⟨aUL, hUL.1, ?_⟩
    rw [abs_of_neg (show aUL 0 - y 0 < 0 by linarith [h1.1]),
      abs_of_pos (show 0 < aUL 1 - y 1 by linarith [h1.2]),
      abs_of_neg (show aUL 0 - z 0 < 0 by linarith [h1.1]),
      abs_of_pos (show 0 < aUL 1 - z 1 by linarith [h1.2])]
    linarith
  · push Not at d0
    refine ⟨aLR, hLR.1, ?_⟩
    rw [abs_of_pos (show 0 < aLR 0 - y 0 by linarith [h4.1]),
      abs_of_neg (show aLR 1 - y 1 < 0 by linarith [h4.2]),
      abs_of_pos (show 0 < aLR 0 - z 0 by linarith [h4.1]),
      abs_of_neg (show aLR 1 - z 1 < 0 by linarith [h4.2])]
    linarith
  · push Not at d0 d1
    refine ⟨aUR, hUR.1, ?_⟩
    rw [abs_of_pos (show 0 < aUR 0 - y 0 by linarith [h2.1]),
      abs_of_pos (show 0 < aUR 1 - y 1 by linarith [h2.2]),
      abs_of_pos (show 0 < aUR 0 - z 0 by linarith [h2.1]),
      abs_of_pos (show 0 < aUR 1 - z 1 by linarith [h2.2])]
    linarith

/-- (F1), "only if", for the open quadrant of signs `(s₀, s₁)`: if `x ∈ int 𝒫(B)` (`φ = ℓ¹`, `B` finite), then `B`
meets `{z | s₀ (z₁ - x₁) < 0, s₁ (z₂ - x₂) < 0}`. -/
lemma exists_mem_quadrant {B : Set Plane} (hB : B.Finite) {x : Plane}
    (hx : x ∈ interior (paretoHull ellOne B)) {s₀ s₁ : ℝ} (hs₀ : s₀ * s₀ = 1) (hs₁ : s₁ * s₁ = 1) :
    ∃ a ∈ B, s₀ * (a 0 - x 0) < 0 ∧ s₁ * (a 1 - x 1) < 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  set x' : Plane := pt (x 0 - s₀ * (ε / 2)) (x 1 - s₁ * (ε / 2)) with hx'
  have hx'0 : x' 0 = x 0 - s₀ * (ε / 2) := by simp only [hx', pt_zero]
  have hx'1 : x' 1 = x 1 - s₁ * (ε / 2) := by simp only [hx', pt_one]
  have hx'mem : ∀ y, y ≠ x' → ∃ a ∈ B, ellOne (a - x') < ellOne (a - y) := by
    have hmem : x' ∈ paretoHull ellOne B := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq := norm_sq_eq_coord (x' - x)
      have hd0 : (x' - x) 0 = -(s₀ * (ε / 2)) := by rw [PiLp.sub_apply, hx'0]; ring
      have hd1 : (x' - x) 1 = -(s₁ * (ε / 2)) := by rw [PiLp.sub_apply, hx'1]; ring
      rw [hd0, hd1] at hsq
      have hsq' : ‖x' - x‖ ^ 2 = ε ^ 2 / 2 := by
        rw [hsq]; linear_combination (ε / 2) ^ 2 * hs₀ + (ε / 2) ^ 2 * hs₁
      nlinarith [norm_nonneg (x' - x)]
    exact hmem
  have hclosed : ∃ a ∈ B, s₀ * (a 0 - x' 0) ≤ 0 ∧ s₁ * (a 1 - x' 1) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ a ∈ B, ∀ᶠ t in 𝓝 (0 : ℝ),
        (0 < s₀ * (a 0 - x' 0) → t ≤ s₀ * (a 0 - x' 0)) ∧ (0 < s₁ * (a 1 - x' 1) → t ≤ s₁ * (a 1 - x' 1)) :=
      fun a _ => (eventually_le_of_pos _).and (eventually_le_of_pos _)
    obtain ⟨t, ht, htpos⟩ := ((((Filter.eventually_all_finite hB).2 hev).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
    have htpos' : 0 < t := htpos
    have hne : (pt (x' 0 + s₀ * t) (x' 1 + s₁ * t) : Plane) ≠ x' := by
      intro h
      have h0 := congrArg (fun z : Plane => z 0) h
      simp only [pt_zero] at h0
      have h00 : s₀ * t = 0 := by linarith
      rcases mul_eq_zero.1 h00 with h' | h'
      · rw [h'] at hs₀; norm_num at hs₀
      · exact htpos'.ne' h'
    obtain ⟨a, haB, hlt⟩ := hx'mem _ hne
    simp only [ellOne_apply, PiLp.sub_apply, pt_zero, pt_one] at hlt
    have e0 : a 0 - (x' 0 + s₀ * t) = (a 0 - x' 0) - s₀ * t := by ring
    have e1 : a 1 - (x' 1 + s₁ * t) = (a 1 - x' 1) - s₁ * t := by ring
    rw [e0, e1] at hlt
    obtain ⟨ht0, ht1⟩ := ht a haB
    have hor : 0 < s₀ * (a 0 - x' 0) ∨ 0 < s₁ * (a 1 - x' 1) := by
      by_cases h : 0 < s₀ * (a 0 - x' 0)
      · exact Or.inl h
      · exact Or.inr (hcon a haB (not_lt.1 h))
    have B0 := abs_sub_mul_le (d := a 0 - x' 0) hs₀ htpos'.le
    have B1 := abs_sub_mul_le (d := a 1 - x' 1) hs₁ htpos'.le
    rcases hor with h | h
    · have E0 := abs_sub_mul_eq hs₀ h (ht0 h)
      linarith
    · have E1 := abs_sub_mul_eq hs₁ h (ht1 h)
      linarith
  obtain ⟨a, haB, h0, h1⟩ := hclosed
  refine ⟨a, haB, ?_, ?_⟩
  · have : s₀ * (a 0 - x 0) = s₀ * (a 0 - x' 0) - (ε / 2) * (s₀ * s₀) := by rw [hx'0]; ring
    rw [this, hs₀]; linarith
  · have : s₁ * (a 1 - x 1) = s₁ * (a 1 - x' 1) - (ε / 2) * (s₁ * s₁) := by rw [hx'1]; ring
    rw [this, hs₁]; linarith

/-- **Step (F1) holds**: for `φ = ℓ¹` and `B` finite, `x ∈ int 𝒫(B)` iff `B` meets the four open quadrants at `x`. -/
theorem prop43RefQuadrantHullStep_holds : Prop43RefQuadrantHullStep := by
  intro B hB x
  constructor
  · intro hx
    obtain ⟨a1, ha1, h1, h1'⟩ := exists_mem_quadrant hB hx (s₀ := 1) (s₁ := -1) (by norm_num) (by norm_num)
    obtain ⟨a2, ha2, h2, h2'⟩ := exists_mem_quadrant hB hx (s₀ := -1) (s₁ := -1) (by norm_num) (by norm_num)
    obtain ⟨a3, ha3, h3, h3'⟩ := exists_mem_quadrant hB hx (s₀ := 1) (s₁ := 1) (by norm_num) (by norm_num)
    obtain ⟨a4, ha4, h4, h4'⟩ := exists_mem_quadrant hB hx (s₀ := -1) (s₁ := 1) (by norm_num) (by norm_num)
    exact ⟨⟨a1, ha1, by linarith, by linarith⟩, ⟨a2, ha2, by linarith, by linarith⟩,
      ⟨a3, ha3, by linarith, by linarith⟩, ⟨a4, ha4, by linarith, by linarith⟩⟩
  · rintro ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩
    exact mem_interior_paretoHull_of_quadrants ha1 ha2 ha3 ha4

/-! ## The touching argument -/

/-- The test function `ψ(y) = κ (2 + (y₁ + y₂)/2 + |y|²)` of the touching argument. -/
noncomputable def testFn (κ : ℝ) (y : Plane) : ℝ :=
  κ * (2 + 1 / 2 * (y 0 + y 1) + (y 0 * y 0 + y 1 * y 1))

lemma proj_apply' (i : Fin 2) (v : Plane) : EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := rfl

lemma contDiff_testFn (κ c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n fun y => testFn κ y + c := by
  have c0 : ContDiff ℝ n fun y : Plane => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have c1 : ContDiff ℝ n fun y : Plane => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact (contDiff_const.mul ((contDiff_const.add (contDiff_const.mul (c0.add c1))).add
    ((c0.mul c0).add (c1.mul c1)))).add contDiff_const

lemma gradient_testFn (κ c : ℝ) (x : Plane) :
    gradient (fun y => testFn κ y + c) x 0 = κ * (1 / 2 + 2 * x 0) ∧
      gradient (fun y => testFn κ y + c) x 1 = κ * (1 / 2 + 2 * x 1) := by
  have d0 : HasFDerivAt (fun y : Plane => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have d1 : HasFDerivAt (fun y : Plane => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hd := HasFDerivAt.add_const c (HasFDerivAt.const_mul (HasFDerivAt.add (HasFDerivAt.add
    (hasFDerivAt_const (2 : ℝ) x) (HasFDerivAt.const_mul (HasFDerivAt.add d0 d1) (1 / 2 : ℝ)))
    (HasFDerivAt.add (HasFDerivAt.mul d0 d0) (HasFDerivAt.mul d1 d1))) κ)
  have key : fderiv ℝ (fun y => testFn κ y + c) x = _ := HasFDerivAt.fderiv hd
  have coord : ∀ v : Plane, gradient (fun y => testFn κ y + c) x 0 * v 0 +
      gradient (fun y => testFn κ y + c) x 1 * v 1 = fderiv ℝ (fun y => testFn κ y + c) x v := fun v => by
    rw [← inner_eq_coord]
    exact InnerProductSpace.toDual_symm_apply
  constructor
  · have h := coord (pt 1 0)
    rw [key] at h
    simp only [smul_apply, add_apply, zero_apply, smul_eq_mul, proj_apply', pt_zero, pt_one] at h
    linear_combination h
  · have h := coord (pt 0 1)
    rw [key] at h
    simp only [smul_apply, add_apply, zero_apply, smul_eq_mul, proj_apply', pt_zero, pt_one] at h
    linear_combination h

lemma coords_of_mem_ball0 {z : Plane} (hz : z ∈ ball0) : |z 0| ≤ 1 / 10 ∧ |z 1| ≤ 1 / 10 := by
  have hn : ‖z‖ ≤ 1 / 10 := by simpa [ball0] using hz
  exact ⟨(abs_coord_le z 0).trans hn, (abs_coord_le z 1).trans hn⟩

lemma lowerProfile_le {y : Plane} (hy : y ∈ ball0) : lowerProfile y ≤ 2 + (y 0 + y 1) / 2 := by
  obtain ⟨h0, h1⟩ := coords_of_mem_ball0 hy
  have h0' := abs_le.1 h0
  have h1' := abs_le.1 h1
  have s0 : Real.sqrt (1 + y 0) ≤ 1 + y 0 / 2 :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y 0)])).trans_eq (Real.sqrt_sq (by linarith))
  have s1 : Real.sqrt (1 + y 1) ≤ 1 + y 1 / 2 :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y 1)])).trans_eq (Real.sqrt_sq (by linarith))
  have m0 := min_le_left (Real.sqrt (1 + y 0)) (Real.sqrt (1 + y 1))
  have m1 := min_le_right (Real.sqrt (1 + y 0)) (Real.sqrt (1 + y 1))
  unfold lowerProfile
  linarith

lemma lowerProfile_zero : lowerProfile 0 = 2 := by
  simp [lowerProfile]

/-- **Step (touching) holds**. -/
theorem prop43RefTouchingStep_holds : Prop43RefTouchingStep := by
  intro κ hκ H f U w hBU hf hH hw hsub
  obtain ⟨husc, htest⟩ := hsub
  have hfin : ∀ x ∈ ball0, w x = ((w x).toReal : EReal) := fun x hx =>
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hw x hx).2)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hw x hx).1)).symm
  have hv : ∀ x ∈ ball0,
      κ * lowerProfile x ≤ (w x).toReal ∧ (w x).toReal ≤ κ * (lowerProfile x + 1 / 200) := by
    intro x hx
    have h := hw x hx
    rw [hfin x hx] at h
    exact ⟨EReal.coe_le_coe_iff.1 h.1, EReal.coe_le_coe_iff.1 h.2⟩
  have hvusc : UpperSemicontinuousOn (fun x => (w x).toReal) ball0 := by
    intro x hx t ht
    have hwx : w x < (t : EReal) := by rw [hfin x hx]; exact EReal.coe_lt_coe_iff.2 ht
    filter_upwards [(husc x (hBU hx) t hwx).filter_mono (nhdsWithin_mono x hBU), self_mem_nhdsWithin]
      with y hy hyB
    rw [hfin y hyB] at hy
    exact EReal.coe_lt_coe_iff.1 hy
  have c0 : Continuous fun z : Plane => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have c1 : Continuous fun z : Plane => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hq : Continuous fun y => testFn κ y :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul (c0.add c1))).add
      ((c0.mul c0).add (c1.mul c1)))
  have hF : UpperSemicontinuousOn (fun y => (w y).toReal + -testFn κ y) ball0 :=
    hvusc.add hq.neg.continuousOn.upperSemicontinuousOn
  have h0mem : (0 : Plane) ∈ ball0 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨x₁, hx₁, hmax⟩ := hF.exists_isMaxOn ⟨0, h0mem⟩ (isCompact_closedBall _ _)
  have hmax' : ∀ y ∈ ball0, (w y).toReal + -testFn κ y ≤ (w x₁).toReal + -testFn κ x₁ :=
    fun y hy => isMaxOn_iff.1 hmax y hy
  have hab : x₁ 0 * x₁ 0 + x₁ 1 * x₁ 1 ≤ 1 / 200 := by
    have e1 := hmax' 0 h0mem
    have e2 := (hv x₁ hx₁).2
    have e3 := mul_le_mul_of_nonneg_left (lowerProfile_le hx₁) hκ.le
    have e4 := (hv 0 h0mem).1
    rw [lowerProfile_zero] at e4
    have e5 : testFn κ 0 = 2 * κ := by
      simp only [testFn, show (0 : Plane) 0 = 0 by simp, show (0 : Plane) 1 = 0 by simp]; ring
    have e6 : testFn κ x₁ = κ * (2 + 1 / 2 * (x₁ 0 + x₁ 1) + (x₁ 0 * x₁ 0 + x₁ 1 * x₁ 1)) := rfl
    rw [e5, e6] at e1
    have : κ * (x₁ 0 * x₁ 0 + x₁ 1 * x₁ 1) ≤ κ * (1 / 200) := by linarith
    exact le_of_mul_le_mul_left this hκ
  have hn2 := norm_sq_eq_coord x₁
  have hx₁n : ‖x₁‖ < 1 / 10 := by nlinarith [norm_nonneg x₁]
  have hball : Metric.closedBall x₁ (1 / 10 - ‖x₁‖) ⊆ ball0 := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_norm_le y x₁
    show y ∈ Metric.closedBall 0 (1 / 10)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  set c : ℝ := (w x₁).toReal + -testFn κ x₁ with hc
  have htouch : TouchesFromAboveEReal (fun y => testFn κ y + c) w x₁ := by
    refine ⟨1 / 10 - ‖x₁‖, by linarith, fun y hy => ?_, ?_⟩
    · have hyB := hball hy
      rw [hfin y hyB]
      exact EReal.coe_le_coe_iff.2 (by show (w y).toReal ≤ testFn κ y + c; linarith [hmax' y hyB])
    · have e : testFn κ x₁ + c = (w x₁).toReal := by rw [hc]; ring
      rw [hfin x₁ hx₁]
      exact congrArg (fun t : ℝ => (t : EReal)) e
  have hsmooth : IsSmoothTestFunctionAt (fun y => testFn κ y + c) x₁ :=
    ⟨univ, univ_mem, (contDiff_testFn κ c).contDiffOn⟩
  have hle := htest x₁ (hBU hx₁) _ hsmooth htouch
  obtain ⟨g0, g1⟩ := gradient_testFn κ c x₁
  have hHg := hH (gradient (fun y => testFn κ y + c) x₁)
  rw [g0, g1] at hHg
  have hfx := hf x₁ hx₁
  have ha : -(1 / 14) < x₁ 0 := by nlinarith [mul_self_nonneg (x₁ 1)]
  have hb : -(1 / 14) < x₁ 1 := by nlinarith [mul_self_nonneg (x₁ 0)]
  have hprod : 25 / 196 < (1 / 2 + 2 * x₁ 0) * (1 / 2 + 2 * x₁ 1) := by
    nlinarith [mul_pos (show 0 < 1 / 2 + 2 * x₁ 0 - 5 / 14 by linarith)
      (show 0 < 1 / 2 + 2 * x₁ 1 - 5 / 14 by linarith)]
  have hk2 : 0 < κ ^ 2 := by positivity
  linarith [mul_pos hk2 (sub_pos.2 hprod)]

/-! ## The density -/

lemma margin_eq : margin = 1 / 10000 := rfl

lemma margin_pos : 0 < margin := by norm_num [margin]

lemma bgRatio_pos : 0 < bgRatio := by norm_num [bgRatio]

lemma bgRatio_lt : bgRatio < 1 / 10 := by norm_num [bgRatio]

lemma trap_nonneg (a b t : ℝ) : 0 ≤ trap a b t := le_max_left _ _

lemma trap_le_one (a b t : ℝ) : trap a b t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma trap_eq_zero_of_le {a b t : ℝ} (h : t ≤ a - margin) : trap a b t = 0 := by
  have h1 : (t - a) / margin ≤ -1 := by rw [div_le_iff₀ margin_pos]; linarith
  have h2 : (t - a) / margin + 1 ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h2))

lemma trap_eq_zero_of_ge {a b t : ℝ} (h : b + margin ≤ t) : trap a b t = 0 := by
  have h1 : (b - t) / margin ≤ -1 := by rw [div_le_iff₀ margin_pos]; linarith
  have h2 : (b - t) / margin + 1 ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans h2))

lemma trap_eq_one {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) : trap a b t = 1 := by
  have h1 : 0 ≤ (t - a) / margin := div_nonneg (by linarith) margin_pos.le
  have h2 : 0 ≤ (b - t) / margin := div_nonneg (by linarith) margin_pos.le
  rw [trap, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

lemma continuous_trap (a b : ℝ) : Continuous (trap a b) :=
  continuous_const.max (continuous_const.min ((((continuous_id.sub continuous_const).div_const _).add
    continuous_const).min (((continuous_const.sub continuous_id).div_const _).add continuous_const)))

lemma boxBump_nonneg (a b c d : ℝ) (z : Plane) : 0 ≤ boxBump a b c d z :=
  le_min (trap_nonneg _ _ _) (trap_nonneg _ _ _)

lemma boxBump_le_one (a b c d : ℝ) (z : Plane) : boxBump a b c d z ≤ 1 :=
  (min_le_left _ _).trans (trap_le_one _ _ _)

/-- The bump of `[a, b] × [c, d]` vanishes at points `ε`-separated from the box in one coordinate. -/
lemma boxBump_eq_zero {a b c d : ℝ} {z : Plane}
    (h : z 0 ≤ a - margin ∨ b + margin ≤ z 0 ∨ z 1 ≤ c - margin ∨ d + margin ≤ z 1) :
    boxBump a b c d z = 0 := by
  rcases h with h | h | h | h
  · rw [boxBump, trap_eq_zero_of_le h]; exact min_eq_left (trap_nonneg _ _ _)
  · rw [boxBump, trap_eq_zero_of_ge h]; exact min_eq_left (trap_nonneg _ _ _)
  · rw [boxBump, trap_eq_zero_of_le h]; exact min_eq_right (trap_nonneg _ _ _)
  · rw [boxBump, trap_eq_zero_of_ge h]; exact min_eq_right (trap_nonneg _ _ _)

lemma boxBump_eq_one {a b c d : ℝ} {z : Plane} (h : z ∈ rect (pt a c) (pt b d)) : boxBump a b c d z = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [pt_zero, pt_one] at h1 h2 h3 h4
  rw [boxBump, trap_eq_one h1 h2, trap_eq_one h3 h4, min_self]

lemma continuous_boxBump (a b c d : ℝ) : Continuous (boxBump a b c d) := by
  have c0 : Continuous fun z : Plane => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have c1 : Continuous fun z : Plane => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact ((continuous_trap a b).comp c0).min ((continuous_trap c d).comp c1)

lemma continuous_chainBump : Continuous chainBump :=
  (continuous_boxBump _ _ _ _).max (continuous_boxBump _ _ _ _)

lemma continuous_wallBump : Continuous wallBump :=
  ((continuous_boxBump _ _ _ _).max (continuous_boxBump _ _ _ _)).max
    ((continuous_boxBump _ _ _ _).max (continuous_boxBump _ _ _ _))

lemma continuous_density (lam : ℝ) : Continuous (density lam) :=
  continuous_const.max ((continuous_const.mul continuous_chainBump).max continuous_wallBump)

lemma chainBump_nonneg (z : Plane) : 0 ≤ chainBump z := (boxBump_nonneg _ _ _ _ _).trans (le_max_left _ _)

lemma chainBump_le_one (z : Plane) : chainBump z ≤ 1 :=
  max_le (boxBump_le_one _ _ _ _ _) (boxBump_le_one _ _ _ _ _)

lemma wallBump_nonneg (z : Plane) : 0 ≤ wallBump z :=
  (boxBump_nonneg _ _ _ _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma wallBump_le_one (z : Plane) : wallBump z ≤ 1 :=
  max_le (max_le (boxBump_le_one _ _ _ _ _) (boxBump_le_one _ _ _ _ _))
    (max_le (boxBump_le_one _ _ _ _ _) (boxBump_le_one _ _ _ _ _))

lemma density_le_one {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (z : Plane) : density lam z ≤ 1 := by
  have hb : bgRatio ≤ 1 := by norm_num [bgRatio]
  refine max_le ?_ (max_le ?_ (wallBump_le_one z))
  · nlinarith [bgRatio_pos]
  · nlinarith [chainBump_le_one z, chainBump_nonneg z]

lemma density_pos {lam : ℝ} (hlam : 0 < lam) (z : Plane) : 0 < density lam z :=
  (mul_pos hlam bgRatio_pos).trans_le (le_max_left _ _)

lemma density_eq_bg {lam : ℝ} (hlam : 0 ≤ lam) {z : Plane} (hc : chainBump z = 0) (hw : wallBump z = 0) :
    density lam z = lam * bgRatio := by
  rw [density, hc, hw, mul_zero, max_self, max_eq_left (mul_nonneg hlam bgRatio_pos.le)]

/-- All bumps vanish on `B`: `f = λ η₀` there. -/
lemma bumps_eq_zero_of_mem_ball0 {z : Plane} (hz : z ∈ ball0) : chainBump z = 0 ∧ wallBump z = 0 := by
  obtain ⟨h0, h1⟩ := coords_of_mem_ball0 hz
  have h0' := abs_le.1 h0
  have h1' := abs_le.1 h1
  have hm := margin_eq
  constructor
  · rw [chainBump, boxBump_eq_zero (a := -1) (b := 1) (c := 2) (d := 3) (z := z)
      (Or.inr (Or.inr (Or.inl (by linarith)))),
      boxBump_eq_zero (a := 2) (b := 3) (c := -1) (d := 1) (z := z) (Or.inl (by linarith)), max_self]
  · rw [wallBump, boxBump_eq_zero (a := 21 / 2) (b := 23 / 2) (c := 21 / 2) (d := 23 / 2) (z := z)
      (Or.inl (by linarith)),
      boxBump_eq_zero (a := -23 / 2) (b := -21 / 2) (c := -23 / 2) (d := -21 / 2) (z := z)
      (Or.inr (Or.inl (by linarith))),
      boxBump_eq_zero (a := 11 / 2) (b := 13 / 2) (c := 1 / 2) (d := 3 / 2) (z := z) (Or.inl (by linarith)),
      boxBump_eq_zero (a := 1 / 2) (b := 3 / 2) (c := 11 / 2) (d := 13 / 2) (z := z) (Or.inl (by linarith)),
      max_self, max_self]

/-- **Step (admissibility of the density) holds**. -/
theorem prop43RefDensityStep_holds : Prop43RefDensityStep := by
  intro lam hlam hlam1
  refine ⟨⟨⟨1, fun x _ => density_le_one hlam.le hlam1 x⟩, fun x _ => density_pos hlam x,
    (continuous_density lam).continuousOn⟩, fun x hx => ?_⟩
  obtain ⟨hc, hw⟩ := bumps_eq_zero_of_mem_ball0 hx
  rw [density_eq_bg hlam.le hc hw]
  nlinarith [bgRatio_lt]

/-! ## The geometry table of the density -/

/-- Tries the four disjuncts of the separation condition of `boxBump_eq_zero` with `linarith`. -/
macro "prop43ref_sep" : tactic =>
  `(tactic| first
    | exact Or.inl (by linarith)
    | exact Or.inr (Or.inl (by linarith))
    | exact Or.inr (Or.inr (Or.inl (by linarith)))
    | exact Or.inr (Or.inr (Or.inr (by linarith))))

lemma rect_coords {a b c d : ℝ} {z : Plane} (h : z ∈ rect (pt a c) (pt b d)) :
    a ≤ z 0 ∧ z 0 ≤ b ∧ c ≤ z 1 ∧ z 1 ≤ d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [pt_zero, pt_one] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma mem_rect_of {a b c d : ℝ} {z : Plane} (h1 : a ≤ z 0) (h2 : z 0 ≤ b) (h3 : c ≤ z 1) (h4 : z 1 ≤ d) :
    z ∈ rect (pt a c) (pt b d) :=
  ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

lemma vadd_coord (x q : Plane) (i : Fin 2) : (x +ᵥ q) i = x i + q i := rfl

lemma chainBump_eq_zero {z : Plane}
    (h1 : z 0 ≤ -1 - margin ∨ 1 + margin ≤ z 0 ∨ z 1 ≤ 2 - margin ∨ 3 + margin ≤ z 1)
    (h2 : z 0 ≤ 2 - margin ∨ 3 + margin ≤ z 0 ∨ z 1 ≤ -1 - margin ∨ 1 + margin ≤ z 1) :
    chainBump z = 0 := by
  rw [chainBump, boxBump_eq_zero h1, boxBump_eq_zero h2, max_self]

lemma wallBump_eq_zero {z : Plane}
    (h3 : z 0 ≤ 21 / 2 - margin ∨ 23 / 2 + margin ≤ z 0 ∨ z 1 ≤ 21 / 2 - margin ∨ 23 / 2 + margin ≤ z 1)
    (h4 : z 0 ≤ -23 / 2 - margin ∨ -21 / 2 + margin ≤ z 0 ∨ z 1 ≤ -23 / 2 - margin ∨ -21 / 2 + margin ≤ z 1)
    (h5 : z 0 ≤ 11 / 2 - margin ∨ 13 / 2 + margin ≤ z 0 ∨ z 1 ≤ 1 / 2 - margin ∨ 3 / 2 + margin ≤ z 1)
    (h6 : z 0 ≤ 1 / 2 - margin ∨ 3 / 2 + margin ≤ z 0 ∨ z 1 ≤ 11 / 2 - margin ∨ 13 / 2 + margin ≤ z 1) :
    wallBump z = 0 := by
  rw [wallBump, boxBump_eq_zero h3, boxBump_eq_zero h4, boxBump_eq_zero h5, boxBump_eq_zero h6, max_self,
    max_self]

lemma density_eq_one_of_wallBump {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) {z : Plane}
    (h : 1 ≤ wallBump z) : density lam z = 1 :=
  le_antisymm (density_le_one hlam hlam1 z) (h.trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Step (the values of the density) holds**. -/
theorem prop43RefDensityValuesStep_holds : Prop43RefDensityValuesStep := by
  intro lam hlam hlam1
  have hm := margin_eq
  have hbg : lam * bgRatio ≤ lam := by have := bgRatio_lt; nlinarith
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun x₀ hx₀ z hz => ?_⟩
  · have key : chainBump z = 1 → wallBump z = 0 → density lam z = lam := fun hc hw => by
      rw [density, hc, hw, mul_one, max_eq_left hlam.le, max_eq_right hbg]
    rcases hz with hz | hz
    · obtain ⟨h1, h2, h3, h4⟩ := rect_coords hz
      refine key ?_ (wallBump_eq_zero (z := z) (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep)
        (by prop43ref_sep))
      rw [chainBump, boxBump_eq_one hz]
      exact max_eq_left (boxBump_le_one _ _ _ _ _)
    · obtain ⟨h1, h2, h3, h4⟩ := rect_coords hz
      refine key ?_ (wallBump_eq_zero (z := z) (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep)
        (by prop43ref_sep))
      rw [chainBump, boxBump_eq_one hz]
      exact max_eq_right (boxBump_le_one _ _ _ _ _)
  · have hw : wallBump z = 0 := by
      rcases hz with hz | hz
      · obtain ⟨h1, h2, h3, h4⟩ := rect_coords hz
        exact wallBump_eq_zero (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep)
      · obtain ⟨h1, h2, h3, h4⟩ := rect_coords hz
        exact wallBump_eq_zero (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep)
    rw [density, hw]
    exact max_le hbg (max_le (by nlinarith [chainBump_le_one z]) hlam.le)
  · rcases hz with hz | hz
    · unfold backgroundBoxes at hz
      rcases hz with ((((hz | hz) | hz) | hz) | hz) | hz <;>
      · obtain ⟨h1, h2, h3, h4⟩ := rect_coords hz
        exact density_eq_bg hlam.le (chainBump_eq_zero (by prop43ref_sep) (by prop43ref_sep))
          (wallBump_eq_zero (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep) (by prop43ref_sep))
    · obtain ⟨hc, hw⟩ := bumps_eq_zero_of_mem_ball0 hz
      exact density_eq_bg hlam.le hc hw
  · obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨q1, q2, q3, q4⟩ := rect_coords hq
    refine density_eq_one_of_wallBump hlam.le hlam1 ?_
    rcases hx₀ with rfl | rfl | rfl | rfl
    · have e0 := vadd_coord (pt 11 11) q 0
      have e1 := vadd_coord (pt 11 11) q 1
      simp only [pt_zero, pt_one] at e0 e1
      have h := boxBump_eq_one (a := 21 / 2) (b := 23 / 2) (c := 21 / 2) (d := 23 / 2) (z := pt 11 11 +ᵥ q)
        (mem_rect_of (by linarith) (by linarith) (by linarith) (by linarith))
      exact h.symm.le.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have e0 := vadd_coord (pt (-11) (-11)) q 0
      have e1 := vadd_coord (pt (-11) (-11)) q 1
      simp only [pt_zero, pt_one] at e0 e1
      have h := boxBump_eq_one (a := -23 / 2) (b := -21 / 2) (c := -23 / 2) (d := -21 / 2)
        (z := pt (-11) (-11) +ᵥ q) (mem_rect_of (by linarith) (by linarith) (by linarith) (by linarith))
      exact h.symm.le.trans ((le_max_right _ _).trans (le_max_left _ _))
    · have e0 := vadd_coord (pt 6 1) q 0
      have e1 := vadd_coord (pt 6 1) q 1
      simp only [pt_zero, pt_one] at e0 e1
      have h := boxBump_eq_one (a := 11 / 2) (b := 13 / 2) (c := 1 / 2) (d := 3 / 2) (z := pt 6 1 +ᵥ q)
        (mem_rect_of (by linarith) (by linarith) (by linarith) (by linarith))
      exact h.symm.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have e0 := vadd_coord (pt 1 6) q 0
      have e1 := vadd_coord (pt 1 6) q 1
      simp only [pt_zero, pt_one] at e0 e1
      have h := boxBump_eq_one (a := 1 / 2) (b := 3 / 2) (c := 11 / 2) (d := 13 / 2) (z := pt 1 6 +ᵥ q)
        (mem_rect_of (by linarith) (by linarith) (by linarith) (by linarith))
      exact h.symm.le.trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ## The corner `p = (-1, 1)` of `ℓ¹` and the Hamiltonian -/

/-- The corner `p = (-1, 1) ∈ 𝒩*` of `ℓ¹`, with `(w_p, v_p) = (e₁, e₂)` and `Q_p = [0, ∞)²`. -/
noncomputable def cornerUR : Plane := pt (-1) 1

lemma ellOne_pt (a b : ℝ) : ellOne (pt a b) = |a| + |b| := by
  rw [ellOne_apply]; simp

lemma norm_pt_one_zero : ‖(pt 1 0 : Plane)‖ = 1 := by
  have h := norm_sq_eq_coord (pt 1 0 : Plane)
  simp only [pt_zero, pt_one, mul_zero, mul_one, add_zero] at h
  nlinarith [norm_nonneg (pt 1 0 : Plane)]

lemma norm_pt_zero_one : ‖(pt 0 1 : Plane)‖ = 1 := by
  have h := norm_sq_eq_coord (pt 0 1 : Plane)
  simp only [pt_zero, pt_one, mul_zero, mul_one, zero_add] at h
  nlinarith [norm_nonneg (pt 0 1 : Plane)]

lemma dualNorm_cornerUR : ellOne.dualNorm cornerUR = 1 := by
  apply le_antisymm
  · refine PlanarNorm.dualNorm_le_of_forall fun q => ?_
    rw [inner_eq_coord, ellOne_apply, one_mul]
    simp only [cornerUR, pt_zero, pt_one]
    linarith [neg_abs_le (q 0), le_abs_self (q 1)]
  · have hne : (pt 0 1 : Plane) ≠ 0 := fun h => by
      have := congrArg (fun z : Plane => z 1) h
      simp at this
    have h := ellOne.div_le_dualNorm cornerUR hne
    rw [inner_eq_coord, ellOne_pt] at h
    simpa [cornerUR] using h

lemma mem_facetCone_cornerUR_iff (x : Plane) :
    x ∈ ellOne.facetCone cornerUR ↔ x 0 ≤ 0 ∧ 0 ≤ x 1 := by
  show ⟪x, cornerUR⟫_ℝ = ellOne x ↔ _
  rw [inner_eq_coord, ellOne_apply]
  simp only [cornerUR, pt_zero, pt_one]
  constructor
  · intro h
    constructor
    · by_contra h0
      push Not at h0
      linarith [abs_of_pos h0, le_abs_self (x 1)]
    · by_contra h1
      push Not at h1
      linarith [abs_of_neg h1, neg_abs_le (x 0)]
  · rintro ⟨h0, h1⟩
    rw [abs_of_nonpos h0, abs_of_nonneg h1]
    ring

lemma isFlatConeBasis_cornerUR : ellOne.IsFlatConeBasis cornerUR (pt 1 0) (pt 0 1) := by
  refine ⟨norm_pt_one_zero, norm_pt_zero_one, by simp [cross], ?_⟩
  ext x
  rw [mem_facetCone_cornerUR_iff]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨x 1, -x 0, h1, by linarith, ?_⟩
    refine plane_ext_iff.2 ⟨?_, ?_⟩ <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] <;> ring
  · rintro ⟨c, d, hc, hd, rfl⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    constructor <;> linarith

lemma flatW_flatV_cornerUR : ellOne.flatW cornerUR = pt 1 0 ∧ ellOne.flatV cornerUR = pt 0 1 :=
  isFlatConeBasis_cornerUR.unique
    (PlanarNorm.isFlatConeBasis_flatW_flatV_of_exists ⟨_, _, isFlatConeBasis_cornerUR⟩)

lemma cornerUR_mem : cornerUR ∈ ellOne.cornerSet := by
  refine ⟨dualNorm_cornerUR, fun h => ?_⟩
  rw [PlanarNorm.subdiff_dualNorm_eq dualNorm_cornerUR] at h
  have h1 : (pt 0 1 : Plane) ∈ {q : Plane | ellOne q = 1 ∧ ⟪cornerUR, q⟫_ℝ = 1} := by
    simp [ellOne_pt, inner_eq_coord, cornerUR]
  have h2 : (pt (-1) 0 : Plane) ∈ {q : Plane | ellOne q = 1 ∧ ⟪cornerUR, q⟫_ℝ = 1} := by
    simp [ellOne_pt, inner_eq_coord, cornerUR]
  have h3 := congrArg (fun z : Plane => z 1) (h h1 h2)
  simp at h3

lemma flatCone_cornerUR : ellOne.flatCone cornerUR = {q | 0 ≤ q 0 ∧ 0 ≤ q 1} := by
  ext x
  simp only [PlanarNorm.flatCone, flatW_flatV_cornerUR.1, flatW_flatV_cornerUR.2, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨x 0, x 1, h0, h1, ?_⟩
    refine plane_ext_iff.2 ⟨?_, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] <;> ring

lemma flatCone_neg_cornerUR : ellOne.flatCone (-cornerUR) = {q | q 0 ≤ 0 ∧ q 1 ≤ 0} := by
  rw [PlanarNorm.flatCone_neg, flatCone_cornerUR]
  ext q
  simp only [Set.mem_neg, Set.mem_setOf_eq, PiLp.neg_apply, neg_nonneg]

/-- **Step (Hamiltonian) holds**: `H̄_φ(ξ) ≥ ξ₁ ξ₂` for `φ = ℓ¹`, from the term of the corner `(-1, 1)`. -/
theorem prop43RefHamiltonianStep_holds : Prop43RefHamiltonianStep := by
  intro ξ
  have hi1 : ⟪ξ, (pt 0 1 : Plane)⟫_ℝ = ξ 1 := by rw [inner_eq_coord]; simp
  have hi0 : ⟪ξ, (pt 1 0 : Plane)⟫_ℝ = ξ 0 := by rw [inner_eq_coord]; simp
  have hc : |cross (pt 0 1 : Plane) (pt 1 0)| = 1 := by simp [cross]
  have hterm : ((ξ 0 * ξ 1 : ℝ) : EReal) ≤ ellOne.effHamiltonianE ξ := by
    rw [PlanarNorm.effHamiltonianE]
    refine le_max_of_le_left (le_iSup₂_of_le cornerUR cornerUR_mem (le_of_eq ?_))
    rw [flatW_flatV_cornerUR.1, flatW_flatV_cornerUR.2, hi1, hi0, hc, div_one, mul_comm]
  have htop := (prop26 ellOne).1 ξ
  have hbot : ellOne.effHamiltonianE ξ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hterm
  rw [← EReal.coe_toReal htop hbot] at hterm
  exact EReal.coe_le_coe_iff.1 hterm

/-! ## The hypotheses of Theorem 1.1 -/

lemma convex_domain : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  have key : ∀ i : Fin 2, |x i| < 20 → |y i| < 20 → |(a • x + b • y) i| < 20 := fun i h1 h2 => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < 20 := by
        rcases ha.lt_or_eq with ha' | ha'
        · nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
        · subst ha'
          have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
  exact ⟨key 0 hx.1 hy.1, key 1 hx.2 hy.2⟩

lemma closure_domain_subset : closure domain ⊆ {z : Plane | |z 0| ≤ 20 ∧ |z 1| ≤ 20} := by
  have c0 : Continuous fun z : Plane => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have c1 : Continuous fun z : Plane => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    ((isClosed_le (continuous_abs.comp c0) continuous_const).inter
      (isClosed_le (continuous_abs.comp c1) continuous_const))

lemma isConvexCone_UR : IsConvexCone {q : Plane | 0 ≤ q 0 ∧ 0 ≤ q 1} := by
  refine ⟨fun x hx y hy a b ha hb _ => ?_, ?_, fun c hc x hx => ?_⟩
  · show 0 ≤ (a • x + b • y) 0 ∧ 0 ≤ (a • x + b • y) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  · show 0 ≤ (0 : Plane) 0 ∧ 0 ≤ (0 : Plane) 1
    simp
  · show 0 ≤ (c • x) 0 ∧ 0 ≤ (c • x) 1
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩

lemma isConvexCone_LL : IsConvexCone {q : Plane | q 0 ≤ 0 ∧ q 1 ≤ 0} := by
  refine ⟨fun x hx y hy a b ha hb _ => ?_, ?_, fun c hc x hx => ?_⟩
  · show (a • x + b • y) 0 ≤ 0 ∧ (a • x + b • y) 1 ≤ 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  · show (0 : Plane) 0 ≤ 0 ∧ (0 : Plane) 1 ≤ 0
    simp
  · show (c • x) 0 ≤ 0 ∧ (c • x) 1 ≤ 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- `U = (-20, 20)²` is compatible with `ℓ¹`: at `x₀ ∈ ∂U` on the right or upper side the flat cone `[0, ∞)²` of
`(-1, 1)` supports `U`, on the left or lower side the flat cone `(-∞, 0]²` of `(1, -1)`. -/
lemma isCompatible_domain : IsCompatible ellOne domain := by
  intro x₀ hx₀
  have hfr : ∀ z ∈ closure domain, z ∉ domain → z ∈ frontier domain := fun z hz hz' => by
    rw [isOpen_domain.frontier_eq]; exact ⟨hz, hz'⟩
  rw [isOpen_domain.frontier_eq] at hx₀
  obtain ⟨hcl, hnot⟩ := hx₀
  obtain ⟨h0, h1⟩ := closure_domain_subset hcl
  have h0' := abs_le.1 h0
  have h1' := abs_le.1 h1
  have hcases : (x₀ 0 = 20 ∨ x₀ 1 = 20) ∨ (x₀ 0 = -20 ∨ x₀ 1 = -20) := by
    by_contra h
    push Not at h
    exact hnot ⟨abs_lt.2 ⟨lt_of_le_of_ne h0'.1 (Ne.symm h.2.1), lt_of_le_of_ne h0'.2 h.1.1⟩,
      abs_lt.2 ⟨lt_of_le_of_ne h1'.1 (Ne.symm h.2.2), lt_of_le_of_ne h1'.2 h.1.2⟩⟩
  rcases hcases with hc | hc
  · refine ⟨ellOne.flatCone cornerUR, ⟨?_, ⟨⟨0, ?_, add_zero x₀⟩, hcl⟩, ?_⟩, cornerUR, cornerUR_mem, le_rfl⟩
    · rw [flatCone_cornerUR]; exact isConvexCone_UR
    · rw [flatCone_cornerUR]; exact ⟨le_rfl, le_rfl⟩
    · rintro z ⟨⟨q, hq, rfl⟩, hzcl⟩
      rw [flatCone_cornerUR] at hq
      refine hfr _ hzcl fun hd => ?_
      obtain ⟨hd0, hd1⟩ := hd
      have e0 : (x₀ +ᵥ q) 0 = x₀ 0 + q 0 := rfl
      have e1 : (x₀ +ᵥ q) 1 = x₀ 1 + q 1 := rfl
      rw [e0] at hd0
      rw [e1] at hd1
      rcases hc with hc | hc
      · linarith [le_abs_self (x₀ 0 + q 0), hq.1]
      · linarith [le_abs_self (x₀ 1 + q 1), hq.2]
  · refine ⟨ellOne.flatCone (-cornerUR), ⟨?_, ⟨⟨0, ?_, add_zero x₀⟩, hcl⟩, ?_⟩, -cornerUR,
      PlanarNorm.neg_mem_cornerSet_iff.2 cornerUR_mem, le_rfl⟩
    · rw [flatCone_neg_cornerUR]; exact isConvexCone_LL
    · rw [flatCone_neg_cornerUR]; exact ⟨le_rfl, le_rfl⟩
    · rintro z ⟨⟨q, hq, rfl⟩, hzcl⟩
      rw [flatCone_neg_cornerUR] at hq
      refine hfr _ hzcl fun hd => ?_
      obtain ⟨hd0, hd1⟩ := hd
      have e0 : (x₀ +ᵥ q) 0 = x₀ 0 + q 0 := rfl
      have e1 : (x₀ +ᵥ q) 1 = x₀ 1 + q 1 := rfl
      rw [e0] at hd0
      rw [e1] at hd1
      rcases hc with hc | hc
      · linarith [neg_abs_le (x₀ 0 + q 0), hq.1]
      · linarith [neg_abs_le (x₀ 1 + q 1), hq.2]

/-- **Step (the hypotheses of Theorem 1.1) holds**. -/
theorem prop43RefEfficiencyStep_holds : Prop43RefEfficiencyStep :=
  ⟨PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.2 ⟨cornerUR, cornerUR_mem⟩,
    lemma41 thm21 ellOne domain isOpen_domain isBounded_domain convex_domain, isCompatible_domain⟩

/-! ## (P3): the walls, from Lemma 7.4 -/

lemma mem_interior_flatCone_cornerUR {q : Plane} (h0 : 0 < q 0) (h1 : 0 < q 1) :
    q ∈ interior (ellOne.flatCone cornerUR) := by
  have c0 : Continuous fun z : Plane => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have c1 : Continuous fun z : Plane => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  refine interior_maximal (t := {z : Plane | 0 < z 0 ∧ 0 < z 1}) (fun z hz => ?_)
    ((isOpen_lt continuous_const c0).inter (isOpen_lt continuous_const c1)) ⟨h0, h1⟩
  rw [flatCone_cornerUR]
  exact ⟨hz.1.le, hz.2.le⟩

lemma mem_interior_facetCone_cornerUR {q : Plane} (h0 : q 0 < 0) (h1 : 0 < q 1) :
    q ∈ interior (ellOne.facetCone cornerUR) := by
  have c0 : Continuous fun z : Plane => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have c1 : Continuous fun z : Plane => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  refine interior_maximal (t := {z : Plane | z 0 < 0 ∧ 0 < z 1}) (fun z hz => ?_)
    ((isOpen_lt c0 continuous_const).inter (isOpen_lt continuous_const c1)) ⟨h0, h1⟩
  exact (mem_facetCone_cornerUR_iff z).2 ⟨hz.1.le, hz.2.le⟩

lemma heightReal_nonneg' (A : Set Plane) (x : Plane) : 0 ≤ heightReal ellOne A x := Nat.cast_nonneg _

/-- **Step (P3) holds** (from Lemma 7.4 at the corner `(-1, 1)`, with `c = ρ(1)/2`). -/
theorem prop43RefWallStep_holds : Prop43RefWallStep.{u} := by
  obtain ⟨ρ, hρ, h74⟩ :=
    lemma74.{u} (lemma62 thm21) thm21 ellOne cornerUR cornerUR_mem flatCone_cornerUR
  refine ⟨ρ 1 / 2, half_pos (hρ 1 one_pos), ?_⟩
  intro U f hU hUb hf Ω _ P _ X hX
  filter_upwards [h74 U f hU hUb hf Ω P X hX] with ω hω
  intro x₀ hx₀ hfx₀ hbox
  have ha : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have hbox' : x₀ +ᵥ rect (pt (-((1 / 2 : ℚ) : ℝ)) (-((1 / 2 : ℚ) : ℝ))) (pt ((1 / 2 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)) ⊆
      {x | x ∈ U ∧ f x₀ / 2 < f x} := by
    rw [ha, hfx₀]; exact hbox
  have m1 : (pt 1 1 : Plane) ∈ interior (ellOne.flatCone cornerUR) :=
    mem_interior_flatCone_cornerUR (by simp) (by simp)
  have m2 : (pt 1 (-1) : Plane) ∈ -interior (ellOne.facetCone cornerUR) := by
    rw [Set.mem_neg]; exact mem_interior_facetCone_cornerUR (by simp) (by simp)
  have m3 : (pt (-1) 1 : Plane) ∈ interior (ellOne.facetCone cornerUR) :=
    mem_interior_facetCone_cornerUR (by simp) (by simp)
  have m4 : (pt (-1) (-1) : Plane) ∈ -interior (ellOne.flatCone cornerUR) := by
    rw [Set.mem_neg]; exact mem_interior_flatCone_cornerUR (by simp) (by simp)
  filter_upwards [hω x₀ hx₀ (1 / 2) (by norm_num) hbox' _ _ _ _ (Set.vadd_mem_vadd_set m1)
    (Set.vadd_mem_vadd_set m2) (Set.vadd_mem_vadd_set m3) (Set.vadd_mem_vadd_set m4)] with n hn
  have key : ∀ m s h : ℝ, 0 ≤ m → m + s ≤ h → s ≤ h := fun m s h hm hh => by linarith
  refine le_trans (le_of_eq ?_) (key _ _ _ ?_ hn)
  · rw [hfx₀, ha]; ring
  · exact le_min (le_min (heightReal_nonneg' _ _) (heightReal_nonneg' _ _))
      (le_min (heightReal_nonneg' _ _) (heightReal_nonneg' _ _))

/-! ## The refutations, from the probabilistic step (P1), (P2) -/

/-- **The bounds on `B` hold** given (P1), (P2): all other inputs of `prop43RefBoundsStep_of_steps` are proved. -/
theorem prop43RefBoundsStep_of_chainStep (hC : Prop43RefAntidiagChainStep.{u}) : Prop43RefBoundsStep.{u} :=
  prop43RefBoundsStep_of_steps prop43RefQuadrantHullStep_holds prop43RefDensityStep_holds
    prop43RefDensityValuesStep_holds hC prop43RefWallStep_holds

/-- **Proposition 4.3 is false**, given the probabilistic step (P1), (P2)
(`Prop43RefAntidiagChainStep`, Proposition 3.1 for strict anti-diagonal chains, which follows from
`LongestChainBoxInput`); every other step is proved. -/
theorem not_prop43SubsolutionStmt_of_chainStep (hC : Prop43RefAntidiagChainStep.{u}) :
    ¬ Prop43SubsolutionStmt.{u} :=
  not_prop43_of_steps prop43RefHamiltonianStep_holds prop43RefDensityStep_holds prop43RefTouchingStep_holds
    (prop43RefBoundsStep_of_chainStep hC) thm11PoissonRealizationStep

/-- **Theorem 1.1 is false**, given the probabilistic step (P1), (P2); every other step is
proved, including the hypotheses of Theorem 1.1 for `(ℓ¹, (-20, 20)², density λ)`. -/
theorem not_thm11ParetoConvergenceStmt_of_chainStep (hC : Prop43RefAntidiagChainStep.{u}) :
    ¬ Thm11ParetoConvergenceStmt.{u} :=
  not_thm11_of_steps prop43RefHamiltonianStep_holds prop43RefDensityStep_holds prop43RefTouchingStep_holds
    (prop43RefBoundsStep_of_chainStep hC) thm11PoissonRealizationStep prop43RefEfficiencyStep_holds

/-- **Proposition 4.3 is false** (`prop:subsolution`): for `φ = ℓ¹`, `U = (-20, 20)²` and the continuous admissible density `density λ`, a.s. the upper
half-relaxed limit `u^*` is not a viscosity subsolution of `H̄_φ(Du) = f` in `U`. From the literature input
`LongestChainBoxInput` ([Cal16, Theorem 3]) through (P1), (P2) (`prop43RefAntidiagChainStep_holds`). -/
theorem not_prop43SubsolutionStmt (hI : LongestChainBoxInput) : ¬ Prop43SubsolutionStmt.{u} :=
  not_prop43SubsolutionStmt_of_chainStep (prop43RefAntidiagChainStep_holds hI)

/-- **Theorem 1.1 is false** (`theorem:pareto-convergence`):
the same data satisfy all hypotheses of Theorem 1.1, and a uniform limit would be a subsolution. From
`LongestChainBoxInput` through (P1), (P2). -/
theorem not_thm11ParetoConvergenceStmt (hI : LongestChainBoxInput) : ¬ Thm11ParetoConvergenceStmt.{u} :=
  not_thm11ParetoConvergenceStmt_of_chainStep (prop43RefAntidiagChainStep_holds hI)

end Prop43Refutation

end ParetoPeeling
