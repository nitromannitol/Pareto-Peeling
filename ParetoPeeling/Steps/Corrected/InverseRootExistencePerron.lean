import ParetoPeeling.Defs.Viscosity

/-! # Perron's method for the Dirichlet problem with a barrier

Existence step of Theorem R: given a continuous nonnegative
viscosity supersolution `b` of `H(Dv) ≥ f` in `U` vanishing off `U`, and the comparison principle
(Lemma 4.4), the supremum of the Perron class of upper semicontinuous subsolutions `0 ≤ s ≤ b` is a
continuous viscosity solution of the Dirichlet problem `H(Dw) = f` in `U`, `w = 0` on `∂U`
(Crandall-Ishii-Lions, *User's guide*, Theorem 4.1, specialized).

The upper semicontinuous envelope is `upperEnvelope W x = inf_{r > 0} sup_{B°(x, r)} W` and the lower
one is `lowerEnvelope W = -upperEnvelope (-W)`.
-/

open scoped ContDiff Topology
open Filter Set Metric

namespace ParetoPeeling

namespace InverseRootExistence

/-! ## Semicontinuous envelopes -/

/-- The upper semicontinuous envelope `W^*(x) = inf_{r > 0} sup_{B°(x, r)} W` of a bounded function. -/
noncomputable def upperEnvelope (W : Plane → ℝ) (x : Plane) : ℝ :=
  ⨅ r : Ioi (0 : ℝ), ⨆ y : ball x (r : ℝ), W y

/-- The lower semicontinuous envelope `W_* = -(-W)^*` of a bounded function. -/
noncomputable def lowerEnvelope (W : Plane → ℝ) (x : Plane) : ℝ :=
  -upperEnvelope (fun y => -W y) x

section Envelope

variable {W : Plane → ℝ} {M : ℝ}

lemma bddAbove_ballSup (hM : ∀ y, |W y| ≤ M) (x : Plane) (r : ℝ) :
    BddAbove (range fun y : ball x r => W y) :=
  ⟨M, by rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hM y)⟩

lemma le_ballSup (hM : ∀ y, |W y| ≤ M) {x y : Plane} {r : ℝ} (hy : y ∈ ball x r) :
    W y ≤ ⨆ z : ball x r, W z :=
  le_ciSup (f := fun z : ball x r => W z) (bddAbove_ballSup hM x r) ⟨y, hy⟩

lemma ballSup_le (hM : ∀ y, |W y| ≤ M) (x : Plane) {r : ℝ} (hr : 0 < r) :
    (⨆ y : ball x r, W y) ≤ M := by
  haveI : Nonempty (ball x r) := ⟨⟨x, mem_ball_self hr⟩⟩
  exact ciSup_le fun y => (le_abs_self _).trans (hM y)

lemma bddBelow_envelope (hM : ∀ y, |W y| ≤ M) (x : Plane) :
    BddBelow (range fun r : Ioi (0 : ℝ) => ⨆ y : ball x (r : ℝ), W y) :=
  ⟨-M, by
    rintro _ ⟨r, rfl⟩
    exact (neg_le_of_abs_le (hM x)).trans (le_ballSup hM (mem_ball_self r.2))⟩

lemma le_upperEnvelope (hM : ∀ y, |W y| ≤ M) (x : Plane) : W x ≤ upperEnvelope W x := by
  haveI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  exact le_ciInf fun r => le_ballSup hM (mem_ball_self r.2)

lemma upperEnvelope_le_ballSup (hM : ∀ y, |W y| ≤ M) (x : Plane) {r : ℝ} (hr : 0 < r) :
    upperEnvelope W x ≤ ⨆ y : ball x r, W y :=
  ciInf_le (bddBelow_envelope hM x) (⟨r, hr⟩ : Ioi (0 : ℝ))

/-- Points almost realizing the upper envelope exist in every ball. -/
lemma exists_lt_of_upperEnvelope (hM : ∀ y, |W y| ≤ M) (x : Plane) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) : ∃ y ∈ ball x δ, upperEnvelope W x - ε < W y := by
  have h1 := upperEnvelope_le_ballSup hM x hδ
  have h2 : (⨆ y : ball x δ, W y) - ε < ⨆ y : ball x δ, W y := by linarith
  haveI : Nonempty (ball x δ) := ⟨⟨x, mem_ball_self hδ⟩⟩
  obtain ⟨⟨y, hy⟩, hlt⟩ := exists_lt_of_lt_ciSup h2
  exact ⟨y, hy, by linarith⟩

/-- The upper envelope lies below every majorant continuous at the point. -/
lemma upperEnvelope_le_of_le {g : Plane → ℝ} (hM : ∀ y, |W y| ≤ M) (hWg : ∀ y, W y ≤ g y)
    {x : Plane} (hg : ContinuousAt g x) : upperEnvelope W x ≤ g x := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg (ε / 2) (half_pos hε)
  refine (upperEnvelope_le_ballSup hM x hδ).trans_lt ?_
  haveI : Nonempty (ball x δ) := ⟨⟨x, mem_ball_self hδ⟩⟩
  refine lt_of_le_of_lt (ciSup_le fun y => ?_) (by linarith : g x + ε / 2 < g x + ε)
  have h1 := hball (mem_ball.1 y.2)
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.1 h1).2
  linarith [hWg y]

lemma upperSemicontinuous_upperEnvelope (hM : ∀ y, |W y| ≤ M) :
    UpperSemicontinuous (upperEnvelope W) := by
  intro x t ht
  haveI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt ht
  have hr0 : (0 : ℝ) < r := r.2
  filter_upwards [ball_mem_nhds x (half_pos hr0)] with x' hx'
  refine (upperEnvelope_le_ballSup hM x' (half_pos hr0)).trans_lt (lt_of_le_of_lt ?_ hr)
  haveI : Nonempty (ball x' ((r : ℝ) / 2)) := ⟨⟨x', mem_ball_self (half_pos hr0)⟩⟩
  refine ciSup_le fun y => le_ballSup hM ?_
  have h1 := mem_ball.1 y.2
  have h2 := mem_ball.1 hx'
  rw [mem_ball]
  linarith [dist_triangle (y : Plane) x' x]

lemma abs_neg_le (hM : ∀ y, |W y| ≤ M) : ∀ y, |(fun z => -W z) y| ≤ M := fun y => by
  simpa only [abs_neg] using hM y

lemma lowerEnvelope_le (hM : ∀ y, |W y| ≤ M) (x : Plane) : lowerEnvelope W x ≤ W x :=
  neg_le.2 (le_upperEnvelope (abs_neg_le hM) x)

lemma lowerSemicontinuous_lowerEnvelope (hM : ∀ y, |W y| ≤ M) :
    LowerSemicontinuous (lowerEnvelope W) := by
  intro x t ht
  have ht' : upperEnvelope (fun y => -W y) x < -t := by
    unfold lowerEnvelope at ht; linarith
  filter_upwards [upperSemicontinuous_upperEnvelope (abs_neg_le hM) x (-t) ht'] with x' hx'
  unfold lowerEnvelope; linarith

/-- Points almost realizing the lower envelope exist in every ball. -/
lemma exists_lt_of_lowerEnvelope (hM : ∀ y, |W y| ≤ M) (x : Plane) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) : ∃ y ∈ ball x δ, W y < lowerEnvelope W x + ε := by
  obtain ⟨y, hy, hlt⟩ := exists_lt_of_upperEnvelope (abs_neg_le hM) x hε hδ
  exact ⟨y, hy, by unfold lowerEnvelope; linarith⟩

lemma lowerEnvelope_nonneg (hM : ∀ y, |W y| ≤ M) (h0 : ∀ y, 0 ≤ W y) (x : Plane) :
    0 ≤ lowerEnvelope W x := by
  have := upperEnvelope_le_of_le (g := fun _ => (0 : ℝ)) (abs_neg_le hM)
    (fun y => by simp only [neg_nonpos]; exact h0 y) (x := x) continuousAt_const
  unfold lowerEnvelope; linarith

end Envelope

/-! ## Test functions -/

/-- Two functions differentiable at `z`, ordered near `z` and equal at `z`, have the same
gradient there. -/
lemma gradient_eq_of_le_of_eq {χ g : Plane → ℝ} {z : Plane} (hχ : DifferentiableAt ℝ χ z)
    (hg : DifferentiableAt ℝ g z) (hle : ∀ᶠ y in 𝓝 z, g y ≤ χ y) (heq : χ z = g z) :
    gradient χ z = gradient g z := by
  have hmin : IsLocalMin (χ - g) z := by
    filter_upwards [hle] with y hy
    show χ z - g z ≤ χ y - g y
    rw [heq]; linarith
  have h0 := hmin.fderiv_eq_zero
  rw [(hχ.hasFDerivAt.sub hg.hasFDerivAt).fderiv, sub_eq_zero] at h0
  simp only [gradient, h0]

lemma isSmoothTestFunctionAt_of_mem_interior {ψ : Plane → ℝ} {V : Set Plane}
    (hψ : ContDiffOn ℝ ∞ ψ V) {z : Plane} (hz : z ∈ interior V) : IsSmoothTestFunctionAt ψ z :=
  ⟨V, mem_interior_iff_mem_nhds.1 hz, hψ⟩

lemma continuousAt_gradient_of_smooth {ψ : Plane → ℝ} {x : Plane}
    (hψ : IsSmoothTestFunctionAt ψ x) : ContinuousAt (gradient ψ) x := by
  obtain ⟨V, hV, hψV⟩ := hψ
  have h1 : ContDiffAt ℝ ∞ ψ x := hψV.contDiffAt hV
  have h2 : ContinuousAt (fderiv ℝ ψ) x := h1.continuousAt_fderiv (by simp)
  show ContinuousAt (fun y => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ ψ y)) x
  exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.continuousAt.comp h2

/-- The squared distance to a point is smooth. -/
lemma contDiff_dist_sq (x₀ : Plane) : ContDiff ℝ ∞ (fun y : Plane => ‖y - x₀‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

/-- A local maximum of `s - φ` at an interior point gives the subsolution inequality at the
gradient of `φ`. -/
lemma subsolution_test_of_max {H f : Plane → ℝ} {U : Set Plane} {s φ : Plane → ℝ}
    (hs : IsViscositySubsolution H f U s) {z : Plane} (hz : z ∈ U)
    (hφ : IsSmoothTestFunctionAt φ z) {r : ℝ} (hr : 0 < r)
    (hmax : ∀ y ∈ closedBall z r, s y - φ y ≤ s z - φ z) : H (gradient φ z) ≤ f z := by
  have hψ : IsSmoothTestFunctionAt (fun y => φ y + (s z - φ z)) z := by
    obtain ⟨V, hV, h⟩ := hφ
    exact ⟨V, hV, h.add contDiffOn_const⟩
  have hg : gradient (fun y => φ y + (s z - φ z)) z = gradient φ z := by
    simp only [gradient, fderiv_add_const]
  have := hs.2 z hz _ hψ ⟨r, hr, fun y hy => by linarith [hmax y hy], by ring⟩
  rwa [hg] at this

lemma upperSemicontinuousOn_sub {s φ : Plane → ℝ} {K : Set Plane} (hs : UpperSemicontinuous s)
    (hφ : ContinuousOn φ K) : UpperSemicontinuousOn (fun y => s y - φ y) K := by
  intro z hz t ht
  dsimp only at ht ⊢
  have h1 : ∀ᶠ y in 𝓝[K] z, s y < s z + (t - (s z - φ z)) / 2 :=
    (hs z _ (by linarith)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ y in 𝓝[K] z, φ z - (t - (s z - φ z)) / 2 < φ y :=
    (hφ z hz).eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1, h2] with y hy1 hy2
  linarith

/-! ## The Perron class -/

/-- Standing data of Perron's method: a continuous Hamiltonian with `H(0) = 0`, a positive
continuous right side, a bounded continuous nonnegative supersolution barrier `b` vanishing off
`U`, and the comparison principle of Lemma 4.4 on `U`. -/
structure PerronData (H f : Plane → ℝ) (U : Set Plane) (b : Plane → ℝ) (M : ℝ) : Prop where
  isOpen : IsOpen U
  continuous_H : Continuous H
  H_zero : H 0 = 0
  f_pos : ∀ x ∈ U, 0 < f x
  f_cont : ContinuousOn f U
  b_cont : Continuous b
  b_nonneg : ∀ x, 0 ≤ b x
  b_out : ∀ x ∉ U, b x = 0
  b_le : ∀ x, b x ≤ M
  b_super : IsViscositySupersolution H f U b
  comparison : ∀ w v : Plane → ℝ, UpperSemicontinuousOn w (closure U) →
    LowerSemicontinuousOn v (closure U) → IsViscositySubsolution H f U w →
    IsViscositySupersolution H f U v → (∀ x ∈ frontier U, w x ≤ v x) → ∀ x ∈ U, w x ≤ v x

/-- The Perron class: upper semicontinuous subsolutions `s` with `0 ≤ s ≤ b`. -/
def perronClass (H f : Plane → ℝ) (U : Set Plane) (b : Plane → ℝ) : Set (Plane → ℝ) :=
  {s | UpperSemicontinuous s ∧ IsViscositySubsolution H f U s ∧ ∀ x, 0 ≤ s x ∧ s x ≤ b x}

/-- The Perron supremum. -/
noncomputable def perronSolution (H f : Plane → ℝ) (U : Set Plane) (b : Plane → ℝ)
    (x : Plane) : ℝ :=
  ⨆ s : perronClass H f U b, (s : Plane → ℝ) x

section Perron

variable {H f : Plane → ℝ} {U : Set Plane} {b : Plane → ℝ} {M : ℝ}

lemma zero_mem_perronClass (hd : PerronData H f U b M) :
    (fun _ => (0 : ℝ)) ∈ perronClass H f U b := by
  refine ⟨upperSemicontinuous_const, ⟨upperSemicontinuous_const.upperSemicontinuousOn _, ?_⟩,
    fun x => ⟨le_rfl, hd.b_nonneg x⟩⟩
  rintro x₀ hx₀ ψ hψ ⟨r, hr, hle, heq⟩
  have hg : gradient ψ x₀ = gradient (fun _ : Plane => (0 : ℝ)) x₀ :=
    gradient_eq_of_le_of_eq hψ.differentiableAt (differentiableAt_const _)
      (eventually_of_mem (closedBall_mem_nhds x₀ hr) hle) heq
  rw [hg]
  simp [gradient, hd.H_zero, (hd.f_pos x₀ hx₀).le]

lemma bddAbove_perron (x : Plane) :
    BddAbove (range fun s : perronClass H f U b => (s : Plane → ℝ) x) :=
  ⟨b x, by rintro _ ⟨s, rfl⟩; exact (s.2.2.2 x).2⟩

lemma le_perronSolution {s : Plane → ℝ} (hs : s ∈ perronClass H f U b) (x : Plane) :
    s x ≤ perronSolution H f U b x :=
  le_ciSup (f := fun s : perronClass H f U b => (s : Plane → ℝ) x) (bddAbove_perron x) ⟨s, hs⟩

lemma perronSolution_nonneg (hd : PerronData H f U b M) (x : Plane) :
    0 ≤ perronSolution H f U b x :=
  le_perronSolution (zero_mem_perronClass hd) x

lemma perronSolution_le (hd : PerronData H f U b M) (x : Plane) :
    perronSolution H f U b x ≤ b x := by
  haveI : Nonempty (perronClass H f U b) := ⟨⟨_, zero_mem_perronClass hd⟩⟩
  exact ciSup_le fun s => (s.2.2.2 x).2

lemma abs_perronSolution_le (hd : PerronData H f U b M) (x : Plane) :
    |perronSolution H f U b x| ≤ M := by
  rw [abs_of_nonneg (perronSolution_nonneg hd x)]
  exact (perronSolution_le hd x).trans (hd.b_le x)

/-- Stability of subsolutions under suprema: the upper envelope of the Perron supremum is a
subsolution. A quadratic perturbation makes the contact strict; maxima of `s - φ` for members `s`
nearly realizing the envelope then lie near the contact point. -/
theorem upperEnvelope_perron_subsolution (hd : PerronData H f U b M) :
    IsViscositySubsolution H f U (upperEnvelope (perronSolution H f U b)) := by
  set W := perronSolution H f U b with hWdef
  have hM : ∀ y, |W y| ≤ M := abs_perronSolution_le hd
  refine ⟨(upperSemicontinuous_upperEnvelope hM).upperSemicontinuousOn _, ?_⟩
  rintro x₀ hx₀ ψ hψ ⟨r₀, hr₀, hle, heq⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨V, hV, hψV⟩ := id hψ
  set φ : Plane → ℝ := fun y => ψ y + ‖y - x₀‖ ^ 2 with hφdef
  have hφV : ContDiffOn ℝ ∞ φ V := hψV.add (contDiff_dist_sq x₀).contDiffOn
  have hφx₀ : IsSmoothTestFunctionAt φ x₀ := ⟨V, hV, hφV⟩
  have hgrad : gradient φ x₀ = gradient ψ x₀ :=
    gradient_eq_of_le_of_eq hφx₀.differentiableAt hψ.differentiableAt
      (Eventually.of_forall fun y => le_add_of_nonneg_right (sq_nonneg _)) (by simp [hφdef])
  -- the strict inequality persists near `x₀`
  have hcont : ContinuousAt (fun z => H (gradient φ z) - f z) x₀ :=
    (hd.continuous_H.continuousAt.comp (continuousAt_gradient_of_smooth hφx₀)).sub
      (hd.f_cont.continuousAt (hd.isOpen.mem_nhds hx₀))
  have hpos : 0 < H (gradient φ x₀) - f x₀ := by rw [hgrad]; linarith
  have hnhds : U ∩ interior V ∩ {z | 0 < H (gradient φ z) - f z} ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (hd.isOpen.mem_nhds hx₀) (interior_mem_nhds.2 hV))
      (hcont.eventually (lt_mem_nhds hpos))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hnhds
  set ρ := min (ε / 2) r₀ with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hε) hr₀
  have hρball : closedBall x₀ ρ ⊆ U ∩ interior V ∩ {z | 0 < H (gradient φ z) - f z} :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hεsub
  have hρr₀ : closedBall x₀ ρ ⊆ closedBall x₀ r₀ := closedBall_subset_closedBall (min_le_right _ _)
  have hφc : ContinuousOn φ (closedBall x₀ ρ) :=
    hφV.continuousOn.mono fun z hz => interior_subset (hρball hz).1.2
  -- the approximating member
  set a := ρ / 2 with hadef
  have ha : 0 < a := half_pos hρ
  have hψc : ContinuousAt ψ x₀ := hψ.differentiableAt.continuousAt
  obtain ⟨δ₁, hδ₁, hψδ⟩ := Metric.continuousAt_iff.1 hψc (a ^ 2 / 3) (by positivity)
  set δ := min δ₁ (a / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (half_pos ha)
  obtain ⟨y, hy, hyW⟩ := exists_lt_of_upperEnvelope hM x₀ (by positivity : 0 < a ^ 2 / 6) hδ
  have ha6 : 0 < a ^ 2 / 6 := by positivity
  have hWy : W y - a ^ 2 / 6 < W y := by linarith
  haveI : Nonempty (perronClass H f U b) := ⟨⟨_, zero_mem_perronClass hd⟩⟩
  obtain ⟨⟨s, hs⟩, hsy⟩ := exists_lt_of_lt_ciSup (hWdef ▸ hWy)
  simp only at hsy
  have hyd : dist y x₀ < δ := mem_ball.1 hy
  have hyρ : y ∈ closedBall x₀ ρ := by
    rw [mem_closedBall]
    have : δ ≤ ρ := (min_le_right _ _).trans (by linarith)
    linarith
  -- the maximum of `s - φ` on the closed ball
  obtain ⟨z, hz, hzmax⟩ := (upperSemicontinuousOn_sub hs.1 hφc).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hρ.le⟩ (isCompact_closedBall x₀ ρ)
  have hzmax' : ∀ y' ∈ closedBall x₀ ρ, s y' - φ y' ≤ s z - φ z := fun y' hy' => hzmax hy'
  have hsz : s z ≤ ψ z :=
    ((le_perronSolution hs z).trans (le_upperEnvelope hM z)).trans (hle z (hρr₀ hz))
  have hzy := hzmax' y hyρ
  have hψy : |ψ y - ψ x₀| < a ^ 2 / 3 := by
    have := hψδ (lt_of_lt_of_le hyd (min_le_left _ _)); rwa [Real.dist_eq] at this
  have hqy : ‖y - x₀‖ ^ 2 < a ^ 2 / 4 := by
    have h1 : ‖y - x₀‖ < a / 2 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hyd (min_le_right _ _)
    have h0 : 0 ≤ ‖y - x₀‖ := norm_nonneg _
    nlinarith
  have hqz : ‖z - x₀‖ ^ 2 < a ^ 2 := by
    simp only [hφdef] at hzy
    have := (abs_lt.1 hψy).2
    linarith
  have hza : ‖z - x₀‖ < a := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (z - x₀)]
  -- the subsolution inequality at the maximum
  have hzU : z ∈ U := (hρball hz).1.1
  have hzV : z ∈ interior V := (hρball hz).1.2
  have hball : ∀ y' ∈ closedBall z a, s y' - φ y' ≤ s z - φ z := by
    intro y' hy'
    refine hzmax' y' ?_
    rw [mem_closedBall] at hy' ⊢
    have := dist_triangle y' z x₀
    rw [dist_eq_norm z x₀] at this
    linarith
  have htest := subsolution_test_of_max hs.2.1 hzU (isSmoothTestFunctionAt_of_mem_interior hφV hzV)
    ha hball
  have := (hρball hz).2
  simp only [mem_setOf_eq] at this
  linarith

lemma upperEnvelope_perron_mem (hd : PerronData H f U b M) :
    upperEnvelope (perronSolution H f U b) ∈ perronClass H f U b := by
  have hM := abs_perronSolution_le hd
  refine ⟨upperSemicontinuous_upperEnvelope hM, upperEnvelope_perron_subsolution hd, fun x => ⟨?_, ?_⟩⟩
  · exact (perronSolution_nonneg hd x).trans (le_upperEnvelope hM x)
  · exact upperEnvelope_le_of_le hM (perronSolution_le hd) hd.b_cont.continuousAt

lemma upperEnvelope_perron_eq (hd : PerronData H f U b M) :
    upperEnvelope (perronSolution H f U b) = perronSolution H f U b :=
  funext fun x => le_antisymm (le_perronSolution (upperEnvelope_perron_mem hd) x)
    (le_upperEnvelope (abs_perronSolution_le hd) x)

lemma perronSolution_mem (hd : PerronData H f U b M) :
    perronSolution H f U b ∈ perronClass H f U b := by
  have := upperEnvelope_perron_mem hd
  rwa [upperEnvelope_perron_eq hd] at this

/-- The bump construction: the lower envelope of the Perron supremum is a supersolution. If a
smooth lower test were a strict classical subsolution, the maximum of the Perron supremum and a
raised, quadratically bent copy of the test, patched inside a small ball, would be a larger member
of the Perron class. -/
theorem lowerEnvelope_perron_supersolution (hd : PerronData H f U b M) :
    IsViscositySupersolution H f U (lowerEnvelope (perronSolution H f U b)) := by
  set W := perronSolution H f U b with hWdef
  have hM : ∀ y, |W y| ≤ M := abs_perronSolution_le hd
  have hWmem : W ∈ perronClass H f U b := perronSolution_mem hd
  refine ⟨(lowerSemicontinuous_lowerEnvelope hM).lowerSemicontinuousOn _, ?_⟩
  rintro x₀ hx₀ ψ hψ ⟨r₀, hr₀, hle, heq⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨V, hV, hψV⟩ := id hψ
  have hcn : Continuous fun y : Plane => ‖y - x₀‖ := by fun_prop
  set φ : Plane → ℝ := fun y => ψ y - ‖y - x₀‖ ^ 2 with hφdef
  have hφV : ContDiffOn ℝ ∞ φ V := hψV.sub (contDiff_dist_sq x₀).contDiffOn
  have hφx₀ : IsSmoothTestFunctionAt φ x₀ := ⟨V, hV, hφV⟩
  have hgrad : gradient ψ x₀ = gradient φ x₀ :=
    gradient_eq_of_le_of_eq hψ.differentiableAt hφx₀.differentiableAt
      (Eventually.of_forall fun y => sub_le_self _ (sq_nonneg _)) (by simp [hφdef])
  have hcont : ContinuousAt (fun z => f z - H (gradient φ z)) x₀ :=
    (hd.f_cont.continuousAt (hd.isOpen.mem_nhds hx₀)).sub
      (hd.continuous_H.continuousAt.comp (continuousAt_gradient_of_smooth hφx₀))
  have hpos : 0 < f x₀ - H (gradient φ x₀) := by rw [← hgrad]; linarith
  have hnhds : U ∩ interior V ∩ {z | 0 < f z - H (gradient φ z)} ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (hd.isOpen.mem_nhds hx₀) (interior_mem_nhds.2 hV))
      (hcont.eventually (lt_mem_nhds hpos))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hnhds
  set ρ := min (ε / 2) r₀ with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hε) hr₀
  have hρball : closedBall x₀ ρ ⊆ U ∩ interior V ∩ {z | 0 < f z - H (gradient φ z)} :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hεsub
  have hρr₀ : ρ ≤ r₀ := min_le_right _ _
  have hmemρ : ∀ y, ‖y - x₀‖ ≤ ρ → y ∈ closedBall x₀ ρ := fun y hy => by
    rw [mem_closedBall, dist_eq_norm]; exact hy
  set η := ρ ^ 2 / 8 with hηdef
  have hη : 0 < η := by positivity
  -- `φ + η` lies strictly below `W` on the annulus `ρ/2 ≤ |y - x₀| ≤ ρ`
  have hann : ∀ y, ρ / 2 ≤ ‖y - x₀‖ → ‖y - x₀‖ ≤ ρ → φ y + η < W y := by
    intro y h1 h2
    have hyb : y ∈ closedBall x₀ r₀ := by rw [mem_closedBall, dist_eq_norm]; linarith
    have hψL := hle y hyb
    have hLW := lowerEnvelope_le hM y
    have hq : ρ ^ 2 / 4 ≤ ‖y - x₀‖ ^ 2 := by
      have := mul_le_mul h1 h1 (by linarith) (by linarith)
      nlinarith
    have hρ2 : 0 < ρ ^ 2 := by positivity
    simp only [hφdef, hηdef]
    linarith
  set Z : Plane → ℝ := fun y => if ‖y - x₀‖ < ρ then max (W y) (φ y + η) else W y with hZdef
  have hWZ : ∀ y, W y ≤ Z y := fun y => by
    simp only [hZdef]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hZW : ∀ y, ρ / 2 ≤ ‖y - x₀‖ → Z y = W y := fun y hy => by
    simp only [hZdef]
    split_ifs with h
    · exact max_eq_left (hann y hy h.le).le
    · rfl
  have hZin : ∀ y, ‖y - x₀‖ < ρ → Z y = max (W y) (φ y + η) := fun y hy => by
    simp only [hZdef, if_pos hy]
  have hφsm : ∀ y, ‖y - x₀‖ < ρ → IsSmoothTestFunctionAt φ y := fun y hy =>
    isSmoothTestFunctionAt_of_mem_interior hφV (hρball (hmemρ y hy.le)).1.2
  -- `Z` is upper semicontinuous
  have hZusc : UpperSemicontinuous Z := by
    intro y t ht
    by_cases hy : ‖y - x₀‖ < ρ
    · rw [hZin y hy, max_lt_iff] at ht
      have h1 := hWmem.1 y t ht.1
      have h2 : ∀ᶠ y' in 𝓝 y, φ y' + η < t :=
        ((hφsm y hy).differentiableAt.continuousAt.add continuousAt_const).eventually
          (gt_mem_nhds ht.2)
      have h3 : ∀ᶠ y' in 𝓝 y, ‖y' - x₀‖ < ρ := hcn.continuousAt.eventually (gt_mem_nhds hy)
      filter_upwards [h1, h2, h3] with y' h1' h2' h3'
      rw [hZin y' h3']
      exact max_lt h1' h2'
    · push Not at hy
      rw [hZW y (by linarith)] at ht
      have h1 := hWmem.1 y t ht
      have h3 : ∀ᶠ y' in 𝓝 y, ρ / 2 < ‖y' - x₀‖ :=
        hcn.continuousAt.eventually (lt_mem_nhds (by linarith))
      filter_upwards [h1, h3] with y' h1' h3'
      rw [hZW y' h3'.le]
      exact h1'
  -- `Z` is a subsolution
  have hZsub : IsViscositySubsolution H f U Z := by
    refine ⟨hZusc.upperSemicontinuousOn _, ?_⟩
    rintro z hz χ hχ ⟨r, hr, hleχ, heqχ⟩
    by_cases hzW : Z z = W z
    · exact hWmem.2.1.2 z hz χ hχ ⟨r, hr, fun y hy => (hWZ y).trans (hleχ y hy), heqχ.trans hzW⟩
    · have hzρ : ‖z - x₀‖ < ρ := by
        by_contra h
        push Not at h
        exact hzW (hZW z (by linarith))
      have hZz : Z z = φ z + η := by
        rw [hZin z hzρ] at hzW ⊢
        rcases le_total (W z) (φ z + η) with h | h
        · exact max_eq_right h
        · exact absurd (max_eq_left h) hzW
      set r' := min r ((ρ - ‖z - x₀‖) / 2) with hr'def
      have hr' : 0 < r' := lt_min hr (by linarith)
      have hle' : ∀ y ∈ closedBall z r', φ y + η ≤ χ y := by
        intro y hy
        have hyz : dist y z ≤ (ρ - ‖z - x₀‖) / 2 :=
          (mem_closedBall.1 hy).trans (min_le_right _ _)
        have hyρ : ‖y - x₀‖ < ρ := by
          have := dist_triangle y z x₀
          rw [dist_eq_norm y x₀, dist_eq_norm z x₀] at this
          linarith
        calc φ y + η ≤ Z y := by rw [hZin y hyρ]; exact le_max_right _ _
          _ ≤ χ y := hleχ y (closedBall_subset_closedBall (min_le_left _ _) hy)
      have hφz := hφsm z hzρ
      have hg : gradient χ z = gradient (fun y => φ y + η) z :=
        gradient_eq_of_le_of_eq hχ.differentiableAt (hφz.differentiableAt.add_const η)
          (eventually_of_mem (closedBall_mem_nhds z hr') hle') (heqχ.trans hZz)
      have hg' : gradient (fun y => φ y + η) z = gradient φ z := by
        simp only [gradient, fderiv_add_const]
      have := (hρball (hmemρ z hzρ.le)).2
      simp only [mem_setOf_eq] at this
      rw [hg, hg']
      linarith
  -- `Z ≤ b` by comparison, so `Z` belongs to the Perron class
  have hout : ∀ x ∉ U, Z x = W x := fun x hx => hZW x (by
    by_contra h
    push Not at h
    exact hx (hρball (hmemρ x (by linarith))).1.1)
  have hZb : ∀ x, Z x ≤ b x := by
    intro x
    by_cases hx : x ∈ U
    · refine hd.comparison Z b (hZusc.upperSemicontinuousOn _)
        (hd.b_cont.lowerSemicontinuous.lowerSemicontinuousOn _) hZsub hd.b_super
        (fun y hy => ?_) x hx
      have hyU : y ∉ U := by rw [hd.isOpen.frontier_eq] at hy; exact hy.2
      rw [hout y hyU]
      exact (hWmem.2.2 y).2
    · rw [hout x hx]
      exact (hWmem.2.2 x).2
  have hZmem : Z ∈ perronClass H f U b :=
    ⟨hZusc, hZsub, fun x => ⟨(hWmem.2.2 x).1.trans (hWZ x), hZb x⟩⟩
  -- but `Z` exceeds `W` near `x₀`
  have hφc0 : ContinuousAt φ x₀ := hφx₀.differentiableAt.continuousAt
  obtain ⟨δ₁, hδ₁, hφδ⟩ := Metric.continuousAt_iff.1 hφc0 (η / 2) (half_pos hη)
  obtain ⟨y, hy, hyW⟩ := exists_lt_of_lowerEnvelope hM x₀ (half_pos hη) (lt_min hδ₁ hρ)
  have hyd : dist y x₀ < min δ₁ ρ := mem_ball.1 hy
  have hφy := hφδ (lt_of_lt_of_le hyd (min_le_left _ _))
  rw [Real.dist_eq] at hφy
  have hφx : φ x₀ = lowerEnvelope W x₀ := by simp [hφdef, heq]
  have hyρ : ‖y - x₀‖ < ρ := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hyd (min_le_right _ _)
  have hZy : φ y + η ≤ Z y := by rw [hZin y hyρ]; exact le_max_right _ _
  have hZW' := le_perronSolution hZmem y
  have := (abs_lt.1 hφy).1
  linarith

/-- **Perron's method.** Under `PerronData`, the Perron supremum is a continuous viscosity solution
of the Dirichlet problem, with `0 ≤ w ≤ b`. -/
theorem exists_dirichlet_of_perronData (hd : PerronData H f U b M) :
    ∃ w : Plane → ℝ, Continuous w ∧ IsViscositySolutionDirichlet H f U w ∧
      (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ b x) := by
  set W := perronSolution H f U b with hWdef
  have hM : ∀ y, |W y| ≤ M := abs_perronSolution_le hd
  have hWmem : W ∈ perronClass H f U b := perronSolution_mem hd
  have hLsup := lowerEnvelope_perron_supersolution hd
  have hW0 : ∀ x ∉ U, W x = 0 := fun x hx =>
    le_antisymm ((hWmem.2.2 x).2.trans (hd.b_out x hx).le) (hWmem.2.2 x).1
  have hWL : ∀ x, W x ≤ lowerEnvelope W x := by
    intro x
    by_cases hx : x ∈ U
    · refine hd.comparison W (lowerEnvelope W) (hWmem.1.upperSemicontinuousOn _)
        ((lowerSemicontinuous_lowerEnvelope hM).lowerSemicontinuousOn _) hWmem.2.1 hLsup
        (fun y hy => ?_) x hx
      have hyU : y ∉ U := by rw [hd.isOpen.frontier_eq] at hy; exact hy.2
      rw [hW0 y hyU]
      exact lowerEnvelope_nonneg hM (fun z => (hWmem.2.2 z).1) y
    · rw [hW0 x hx]
      exact lowerEnvelope_nonneg hM (fun z => (hWmem.2.2 z).1) x
  have hWeq : lowerEnvelope W = W :=
    funext fun x => le_antisymm (lowerEnvelope_le hM x) (hWL x)
  have hLsc : LowerSemicontinuous W := by
    have := lowerSemicontinuous_lowerEnvelope hM
    rwa [hWeq] at this
  have hWsup : IsViscositySupersolution H f U W := by
    rwa [hWeq] at hLsup
  have hcont : Continuous W := continuous_iff_lower_upperSemicontinuous.2 ⟨hLsc, hWmem.1⟩
  refine ⟨W, hcont, ⟨hcont.continuousOn, ⟨hcont.continuousOn, hWmem.2.1, hWsup⟩, ?_⟩,
    fun x => (hWmem.2.2 x).1, fun x => (hWmem.2.2 x).2⟩
  intro x hx
  rw [hd.isOpen.frontier_eq] at hx
  exact hW0 x hx.2

end Perron

end InverseRootExistence

end ParetoPeeling
