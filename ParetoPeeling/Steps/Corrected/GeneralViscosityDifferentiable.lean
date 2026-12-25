import ParetoPeeling.Steps.Corrected.GeneralCorollariesContact
import ParetoPeeling.Steps.Corrected.GeneralDoubledTests

/-! # Differentiable viscosity tests -/
open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff
namespace ParetoPeeling

/-- A differentiable test lies within a linear error of its tangent plane. -/
theorem differentiableAt_eventually_tangent_bound {ψ : Plane → ℝ} {x : Plane}
    (hψ : DifferentiableAt ℝ ψ x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |ψ y - ψ x - ⟪gradient ψ x, y - x⟫_ℝ| ≤ ε * ‖y - x‖ := by
  have h := (Asymptotics.isLittleO_iff.mp hψ.hasFDerivAt.isLittleO) hε
  filter_upwards [h] with y hy
  simpa only [Real.norm_eq_abs, inner_gradient_left] using hy

/-- An upper contact by a differentiable test yields an approximate
supergradient inequality in a neighborhood. -/
theorem TouchesFromAbove.eventually_le_tangent {ψ w : Plane → ℝ} {x : Plane}
    (hψ : DifferentiableAt ℝ ψ x) (ht : TouchesFromAbove ψ w x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, w y - w x - ⟪gradient ψ x, y - x⟫_ℝ ≤ ε * ‖y - x‖ := by
  obtain ⟨r, hr, hle, heq⟩ := ht
  have hball : ∀ᶠ y in 𝓝 x, y ∈ closedBall x r :=
    mem_of_superset (ball_mem_nhds x hr) ball_subset_closedBall
  filter_upwards [hball, differentiableAt_eventually_tangent_bound hψ hε] with y hy hb
  have hy' := hle y hy
  have hb' := (abs_le.mp hb).2
  linarith

/-- A strict quadratic perturbation of an approximate supergradient attains
an interior upper contact. -/
theorem exists_quadratic_upper_contact {w : Plane → ℝ} {x p : Plane} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hw : UpperSemicontinuousOn w (closedBall x r))
    (ht : ∀ y ∈ closedBall x r,
      w y - w x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖) :
    ∃ z ∈ ball x r, ∃ c : ℝ,
      TouchesFromAbove (fun y => c + ⟪p, y - x⟫_ℝ + (2 * ε / r) * ‖y - x‖ ^ 2) w z := by
  let φ : Plane → ℝ := fun y => w x + ⟪p, y - x⟫_ℝ + (2 * ε / r) * ‖y - x‖ ^ 2
  have hφc : Continuous φ := by dsimp [φ]; fun_prop
  have husc : UpperSemicontinuousOn (fun y => w y - φ y) (closedBall x r) := by
    simpa only [sub_eq_add_neg, Pi.neg_apply] using hw.add hφc.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨z, hz, hzmax⟩ := husc.exists_isMaxOn
    ⟨x, mem_closedBall_self hr.le⟩ (isCompact_closedBall x r)
  have hzx : w x - φ x ≤ w z - φ z := hzmax (mem_closedBall_self hr.le)
  have hnorm : ‖z - x‖ ≤ r := by simpa [dist_eq_norm] using hz
  have hzin : ‖z - x‖ < r := by
    by_contra hn
    have he : ‖z - x‖ = r := le_antisymm hnorm (le_of_not_gt hn)
    have hh := ht z hz
    dsimp [φ] at hzx
    rw [he] at hh hzx
    have hq : 2 * ε / r * r ^ 2 = 2 * ε * r := by field_simp
    rw [hq] at hzx
    simp only [sub_self, inner_zero_right, norm_zero, add_zero] at hzx
    nlinarith [mul_pos hε hr]
  have hzball : z ∈ ball x r := by simpa [dist_eq_norm] using hzin
  refine ⟨z, hzball, w z - ⟪p, z - x⟫_ℝ - (2 * ε / r) * ‖z - x‖ ^ 2, ?_⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hzball)
  refine ⟨δ / 2, by positivity, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ ball z δ := by
      rw [mem_closedBall] at hy
      rw [mem_ball]
      linarith
    have hyx : y ∈ closedBall x r := ball_subset_closedBall (hδsub hy')
    have h := hzmax hyx
    dsimp [φ] at h
    linarith
  · ring

/-- A linear-plus-quadratic viscosity test is smooth and has the expected gradient. -/
theorem quadratic_jet_test (c a : ℝ) (p x z : Plane) :
    IsSmoothTestFunctionAt (fun y => c + ⟪p, y - x⟫_ℝ + a * ‖y - x‖ ^ 2) z ∧
    gradient (fun y => c + ⟪p, y - x⟫_ℝ + a * ‖y - x‖ ^ 2) z = p + (2 * a) • (z - x) := by
  constructor
  · refine ⟨univ, univ_mem, ?_⟩
    apply ContDiff.contDiffOn
    have hin : ContDiff ℝ ∞ (fun y : Plane => ⟪p, y - x⟫_ℝ) := by
      change ContDiff ℝ ∞ (fun y : Plane => ((InnerProductSpace.toDual ℝ Plane) p) (y - x))
      exact ((InnerProductSpace.toDual ℝ Plane) p).contDiff.comp (contDiff_id.sub contDiff_const)
    exact (contDiff_const.add hin).add (contDiff_const.mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  · have hlin : HasFDerivAt (fun y : Plane => ⟪p, y - x⟫_ℝ)
        ((InnerProductSpace.toDual ℝ Plane) p) z := by
      change HasFDerivAt (fun y : Plane => ((InnerProductSpace.toDual ℝ Plane) p) (y - x)) _ z
      exact (((InnerProductSpace.toDual ℝ Plane) p).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const x))
    have hquad := ((hasFDerivAt_id z).sub_const x).norm_sq.const_mul a
    have hh := (hlin.const_add c).add hquad
    apply HasGradientAt.gradient
    apply hasGradientAt_iff_hasFDerivAt.mpr
    refine hh.congr_fderiv ?_
    ext v
    simp
    ring

/-- Continuous Hamiltonians may be tested against differentiable upper
contacts in the viscosity-subsolution inequality. -/
theorem IsViscositySubsolution.le_of_differentiable_test
    {H f : Plane → ℝ} {U : Set Plane} {w ψ : Plane → ℝ} {x : Plane}
    (hU : IsOpen U) (hH : Continuous H) (hf : ContinuousAt f x)
    (hw : IsViscositySubsolution H f U w) (hx : x ∈ U)
    (hψ : DifferentiableAt ℝ ψ x) (ht : TouchesFromAbove ψ w x) :
    H (gradient ψ x) ≤ f x := by
  by_contra hn
  have hgap : f x < H (gradient ψ x) := lt_of_not_ge hn
  let t := (f x + H (gradient ψ x)) / 2
  have hft : f x < t := by dsimp [t]; linarith
  have hHt : t < H (gradient ψ x) := by dsimp [t]; linarith
  obtain ⟨δ, hδ, hHδ⟩ := Metric.mem_nhds_iff.mp
    (hH.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hHt))
  let ε := δ / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hevent : {y | y ∈ U ∧ f y < t ∧
      w y - w x - ⟪gradient ψ x, y - x⟫_ℝ ≤ ε * ‖y - x‖} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hx, hf.preimage_mem_nhds (isOpen_Iio.mem_nhds hft),
      ht.eventually_le_tangent hψ hε] with y hy hyf hyt
    exact ⟨hy, hyf, hyt⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hevent
  let r := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : closedBall x r ⊆ {y | y ∈ U ∧ f y < t ∧
      w y - w x - ⟪gradient ψ x, y - x⟫_ℝ ≤ ε * ‖y - x‖} := by
    apply (closedBall_subset_ball ?_).trans hρsub
    dsimp [r]; linarith
  obtain ⟨z, hz, c, hc⟩ := exists_quadratic_upper_contact hr hε
    (hw.1.mono fun y hy => (hsub hy).1) (fun y hy => (hsub hy).2.2)
  have hzclosed : z ∈ closedBall x r := ball_subset_closedBall hz
  have hzU := (hsub hzclosed).1
  have hzf := (hsub hzclosed).2.1
  let φ : Plane → ℝ := fun y => c + ⟪gradient ψ x, y - x⟫_ℝ +
    (2 * ε / r) * ‖y - x‖ ^ 2
  have htest := quadratic_jet_test c (2 * ε / r) (gradient ψ x) x z
  have hineq := hw.2 z hzU φ htest.1 hc
  have hnorm : ‖z - x‖ < r := by simpa [dist_eq_norm] using hz
  have hnear : gradient φ z ∈ ball (gradient ψ x) δ := by
    rw [htest.2, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * (2 * ε / r))]
    have hmul : (2 * (2 * ε / r)) * ‖z - x‖ < (2 * (2 * ε / r)) * r :=
      mul_lt_mul_of_pos_left hnorm (by positivity)
    have heq : (2 * (2 * ε / r)) * r = 4 * ε := by field_simp; ring
    rw [heq] at hmul
    dsimp [ε] at hmul
    linarith
  have hh := hHδ hnear
  change t < H (gradient φ z) at hh
  linarith

/-- Continuous Hamiltonians may be tested against differentiable lower
contacts in the viscosity-supersolution inequality. -/
theorem IsViscositySupersolution.le_of_differentiable_test
    {H f : Plane → ℝ} {U : Set Plane} {w ψ : Plane → ℝ} {x : Plane}
    (hU : IsOpen U) (hH : Continuous H) (hf : ContinuousAt f x)
    (hw : IsViscositySupersolution H f U w) (hx : x ∈ U)
    (hψ : DifferentiableAt ℝ ψ x) (ht : TouchesFromBelow ψ w x) :
    f x ≤ H (gradient ψ x) := by
  let H' : Plane → ℝ := fun p => -H (-p)
  let w' : Plane → ℝ := fun y => -w y
  let ψ' : Plane → ℝ := fun y => -ψ y
  have hH' : Continuous H' := (hH.comp continuous_neg).neg
  have hw' : IsViscositySubsolution H' (fun y => -f y) U w' := by
    constructor
    · intro y hy t hyt
      have ht' : -t < w y := by dsimp [w'] at hyt; linarith
      filter_upwards [hw.1 y hy (-t) ht'] with z hz
      dsimp [w']
      linarith
    · intro y hy χ hχ htouch
      have hs : IsSmoothTestFunctionAt (fun z => -χ z) y := by
        obtain ⟨V, hV, hχV⟩ := hχ
        exact ⟨V, hV, hχV.neg⟩
      have hcontact : TouchesFromBelow (fun z => -χ z) w y := by
        obtain ⟨r, hr, hle, heq⟩ := htouch
        refine ⟨r, hr, ?_, ?_⟩
        · intro z hz
          have h := hle z hz
          dsimp [w'] at h
          linarith
        · dsimp [w'] at heq
          linarith
      have hg : gradient (fun z => -χ z) y = -gradient χ y := by
        simp [gradient, fderiv_fun_neg]
      have h := hw.2 y hy _ hs hcontact
      rw [hg] at h
      dsimp [H']
      linarith
  have ht' : TouchesFromAbove ψ' w' x := by
    obtain ⟨r, hr, hle, heq⟩ := ht
    refine ⟨r, hr, ?_, ?_⟩
    · intro y hy
      have h := hle y hy
      dsimp [ψ', w']
      linarith
    · dsimp [ψ', w']
      linarith
  have hψ' : DifferentiableAt ℝ ψ' x := hψ.neg
  have h := hw'.le_of_differentiable_test hU hH' hf.neg hx hψ' ht'
  have hg : gradient ψ' x = -gradient ψ x := by
    simp [ψ', gradient, fderiv_fun_neg]
  rw [hg] at h
  dsimp [H'] at h
  simp only [neg_neg] at h
  linarith

end ParetoPeeling
