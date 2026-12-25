import ParetoPeeling.Steps.Corrected.InverseRootExistencePerron

/-! # Soft-minimum contacts

Test-function construction of the envelope lemma of Theorem R: the smooth soft minimum
`M_β(a, b) = -β⁻¹ log (e^{-βa} + e^{-βb})`, and the upper test for a subsolution `w` obtained by
inverting `a ↦ M_β(a, c)` at a maximum of `M_β(w(x), c) - Φ(x)`. Its gradient is `DΦ / μ`, with the
soft weight `μ = e^{-βw}/(e^{-βw} + e^{-βc})`, so `H(DΦ) ≤ μ² f` for a positively two-homogeneous
Hamiltonian.
-/

open scoped ContDiff Topology InnerProductSpace
open Filter Set Metric

namespace ParetoPeeling

namespace InverseRootExistence

/-- The soft minimum `M_β(a, b) = -β⁻¹ log (e^{-βa} + e^{-βb})`. -/
noncomputable def softMin (β a b : ℝ) : ℝ :=
  -(1 / β) * Real.log (Real.exp (-β * a) + Real.exp (-β * b))

/-- The soft weight `e^{-βa} / (e^{-βa} + e^{-βb})`, the partial derivative of `M_β` in `a`. -/
noncomputable def softWeight (β a b : ℝ) : ℝ :=
  Real.exp (-β * a) / (Real.exp (-β * a) + Real.exp (-β * b))

section SoftMin

variable {β : ℝ}

lemma softMin_comm (a b : ℝ) : softMin β a b = softMin β b a := by
  unfold softMin; rw [add_comm (Real.exp _)]

lemma exp_neg_mul_softMin (hβ : 0 < β) (a b : ℝ) :
    Real.exp (-β * softMin β a b) = Real.exp (-β * a) + Real.exp (-β * b) := by
  unfold softMin
  have hβ' := hβ.ne'
  have : -β * (-(1 / β) * Real.log (Real.exp (-β * a) + Real.exp (-β * b))) =
      Real.log (Real.exp (-β * a) + Real.exp (-β * b)) := by field_simp
  rw [this, Real.exp_log (by positivity)]

lemma softMin_le_left (hβ : 0 < β) (a b : ℝ) : softMin β a b ≤ a := by
  have h : Real.exp (-β * softMin β a b) ≥ Real.exp (-β * a) := by
    rw [exp_neg_mul_softMin hβ]; linarith [Real.exp_pos (-β * b)]
  have h2 := Real.exp_le_exp.1 h
  nlinarith

lemma softMin_le_min (hβ : 0 < β) (a b : ℝ) : softMin β a b ≤ min a b :=
  le_min (softMin_le_left hβ a b) (softMin_comm a b ▸ softMin_le_left hβ b a)

lemma min_sub_le_softMin (hβ : 0 < β) (a b : ℝ) :
    min a b - Real.log 2 / β ≤ softMin β a b := by
  set m := min a b
  have ha : Real.exp (-β * a) ≤ Real.exp (-β * m) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left a b])
  have hb : Real.exp (-β * b) ≤ Real.exp (-β * m) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right a b])
  have h : Real.exp (-β * softMin β a b) ≤ Real.exp (Real.log 2 + -β * m) := by
    rw [exp_neg_mul_softMin hβ, Real.exp_add, Real.exp_log two_pos]; linarith
  have h2 := Real.exp_le_exp.1 h
  have h3 : Real.log 2 / β * β = Real.log 2 := by field_simp
  nlinarith

lemma softWeight_pos (a b : ℝ) : 0 < softWeight β a b := by
  unfold softWeight; positivity

lemma softWeight_add (a b : ℝ) : softWeight β a b + softWeight β b a = 1 := by
  unfold softWeight
  have h : 0 < Real.exp (-β * a) + Real.exp (-β * b) := by positivity
  rw [add_comm (Real.exp (-β * b)) (Real.exp (-β * a)), ← add_div, div_self h.ne']

lemma continuous_softMin : Continuous fun p : ℝ × ℝ => softMin β p.1 p.2 := by
  unfold softMin
  exact continuous_const.mul ((by fun_prop : Continuous fun p : ℝ × ℝ =>
    Real.exp (-β * p.1) + Real.exp (-β * p.2)).log fun p => by positivity)

end SoftMin

/-- The gradient of `κ • DΦ`-differentiable functions. -/
lemma gradient_eq_smul_of_hasFDerivAt {T Φ : Plane → ℝ} {x : Plane} {κ : ℝ}
    (h : HasFDerivAt T (κ • fderiv ℝ Φ x) x) : gradient T x = κ • gradient Φ x := by
  simp [gradient, h.fderiv]

/-- **Soft-minimum contact** (eqs. (R7)-(R9)). If `M_β(w(x), c) - Φ(x)` has a local maximum at an
interior point `xh`, then `H(DΦ(xh)) ≤ μ² f(xh)` with the soft weight `μ`. The upper test for `w`
is `T = σ ∘ (Φ + const)`, `σ(s) = -β⁻¹ log (e^{-βs} - e^{-βc})` the inverse of `a ↦ M_β(a, c)`. -/
theorem softMin_contact {H f : Plane → ℝ} {U : Set Plane} {w Φ : Plane → ℝ}
    (hw : IsViscositySubsolution H f U w) (hH : ∀ t : ℝ, 0 < t → ∀ ξ, H (t • ξ) = t ^ 2 * H ξ)
    {β c : ℝ} (hβ : 0 < β) {xh : Plane} (hxh : xh ∈ U) (hΦ : IsSmoothTestFunctionAt Φ xh)
    {r : ℝ} (hr : 0 < r)
    (hmax : ∀ x ∈ closedBall xh r, softMin β (w x) c - Φ x ≤ softMin β (w xh) c - Φ xh) :
    H (gradient Φ xh) ≤ softWeight β (w xh) c ^ 2 * f xh := by
  have hβ' := hβ.ne'
  set E := Real.exp (-β * w xh) with hE
  set K' := Real.exp (-β * c) with hK'
  set m := softMin β (w xh) c with hm
  set S : Plane → ℝ := fun x => Φ x + (m - Φ xh) with hS
  set A : Plane → ℝ := fun x => Real.exp (-β * S x) - K' with hA
  set T : Plane → ℝ := fun x => -(1 / β) * Real.log (A x) with hT
  have hexpm : Real.exp (-β * m) = E + K' := exp_neg_mul_softMin hβ _ _
  have hSx : S xh = m := by simp [hS]
  have hAx : A xh = E := by simp only [hA, hSx, hexpm]; ring
  have hEpos : 0 < E := Real.exp_pos _
  have hApos : 0 < A xh := hAx ▸ hEpos
  obtain ⟨V, hV, hΦV⟩ := id hΦ
  have hΦc : ContinuousAt Φ xh := hΦ.differentiableAt.continuousAt
  have hAc : ContinuousAt A xh := by
    simp only [hA, hS]
    exact ((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hΦc.add continuousAt_const))).sub continuousAt_const)
  set N := interior V ∩ {x | 0 < A x} with hN
  have hNn : N ∈ 𝓝 xh :=
    inter_mem (interior_mem_nhds.2 hV) (hAc.eventually (lt_mem_nhds hApos))
  have hNV : N ⊆ V := fun x hx => interior_subset hx.1
  have hAV : ContDiffOn ℝ ∞ A V := by
    simp only [hA, hS]
    exact ((contDiffOn_const.mul (hΦV.add contDiffOn_const)).exp).sub contDiffOn_const
  have hTN : ContDiffOn ℝ ∞ T N := by
    simp only [hT]
    exact contDiffOn_const.mul ((hAV.mono hNV).log fun x hx => (hx.2 : 0 < A x).ne')
  -- `T` touches `w` from above at `xh`
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hNn
  set r'' := min r (ε / 2) with hr''
  have hr''pos : 0 < r'' := lt_min hr (half_pos hε)
  have htouch : TouchesFromAbove T w xh := by
    refine ⟨r'', hr''pos, fun x hx => ?_, ?_⟩
    · have hxN : x ∈ N := hεN (closedBall_subset_ball
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)) hx)
      have hAxpos : 0 < A x := hxN.2
      have h1 : softMin β (w x) c ≤ S x := by
        have := hmax x (closedBall_subset_closedBall (min_le_left _ _) hx)
        simp only [hS]; linarith
      have h2 : Real.exp (-β * S x) ≤ Real.exp (-β * w x) + K' := by
        rw [← exp_neg_mul_softMin hβ]; exact Real.exp_le_exp.2 (by nlinarith)
      have h3 : Real.log (A x) ≤ -β * w x := by
        rw [Real.log_le_iff_le_exp hAxpos]; simp only [hA]; linarith
      have h4 : (1 / β) * Real.log (A x) ≤ (1 / β) * (-β * w x) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : (1 / β) * (-β * w x) = -w x := by field_simp
      simp only [hT]
      linarith
    · simp only [hT, hAx, hE, Real.log_exp]; field_simp
  have htest := hw.2 xh hxh T ⟨N, hNn, hTN⟩ htouch
  -- the gradient of `T`
  set κ := -(1 / β) * ((Real.exp (-β * S xh) - K')⁻¹ * (Real.exp (-β * S xh) * -β)) with hκ
  have hSd : HasFDerivAt S (fderiv ℝ Φ xh) xh := hΦ.differentiableAt.hasFDerivAt.add_const _
  have hTd : HasFDerivAt T (κ • fderiv ℝ Φ xh) xh := by
    have := (((hSd.const_mul (-β)).exp.sub_const K').log hApos.ne').const_mul (-(1 / β))
    refine this.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, hκ]
    ring
  have hgT : gradient T xh = κ • gradient Φ xh := gradient_eq_smul_of_hasFDerivAt hTd
  set μ := softWeight β (w xh) c with hμ
  have hμpos : 0 < μ := softWeight_pos _ _
  have hK'pos : 0 < K' := Real.exp_pos _
  have hEK : E + K' ≠ 0 := by positivity
  have hE0 : E ≠ 0 := hEpos.ne'
  have hμκ : μ * κ = 1 := by
    have h1 : μ = E / (E + K') := rfl
    have h2 : κ = -(1 / β) * ((Real.exp (-β * m) - K')⁻¹ * (Real.exp (-β * m) * -β)) := by
      rw [hκ, hSx]
    rw [h1, h2, hexpm, add_sub_cancel_right]
    field_simp
  have hgΦ : gradient Φ xh = μ • gradient T xh := by
    rw [hgT, smul_smul, hμκ, one_smul]
  rw [hgΦ, hH μ hμpos]
  exact mul_le_mul_of_nonneg_left htest (sq_nonneg μ)

/-- The gradient of the coordinate test `x ↦ ψ(λx + (1 - λ)y) + |x - x₀|²`. -/
lemma gradient_coordinateTest {ψ : Plane → ℝ} {lam : ℝ} {x y x₀ : Plane}
    (hψ : DifferentiableAt ℝ ψ (lam • x + (1 - lam) • y)) :
    gradient (fun x' => ψ (lam • x' + (1 - lam) • y) + ‖x' - x₀‖ ^ 2) x =
      lam • gradient ψ (lam • x + (1 - lam) • y) + (2 : ℝ) • (x - x₀) := by
  have h1 : HasFDerivAt (fun x' : Plane => lam • x' + (1 - lam) • y)
      (lam • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).const_smul lam).add_const _
  have h2 := (hψ.hasFDerivAt.comp x h1).add ((hasFDerivAt_id x).sub_const x₀).norm_sq
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (h2.congr_fderiv ?_))
  ext v
  simp [gradient]

/-- **Coordinate bound** (eq. (R9)): at a maximum in `x` of
`M_β(w(x), w(y)) - ψ(λx + (1 - λ)y) - |x - x₀|²`, the subsolution `w` satisfies
`√H(λ Dψ + 2(x - x₀)) ≤ μ √f`. -/
theorem coordinate_bound {H f : Plane → ℝ} {U : Set Plane} {w ψ : Plane → ℝ}
    (hw : IsViscositySubsolution H f U w) (hH : ∀ t : ℝ, 0 < t → ∀ ξ, H (t • ξ) = t ^ 2 * H ξ)
    {β : ℝ} (hβ : 0 < β) {lam : ℝ} {x₀ y xh : Plane} (hxh : xh ∈ U) {V : Set Plane}
    (hψV : ContDiffOn ℝ ∞ ψ V) (hbar : lam • xh + (1 - lam) • y ∈ interior V)
    {r : ℝ} (hr : 0 < r)
    (hmax : ∀ x ∈ closedBall xh r, softMin β (w x) (w y) -
        (ψ (lam • x + (1 - lam) • y) + ‖x - x₀‖ ^ 2) ≤
      softMin β (w xh) (w y) - (ψ (lam • xh + (1 - lam) • y) + ‖xh - x₀‖ ^ 2)) :
    Real.sqrt (H (lam • gradient ψ (lam • xh + (1 - lam) • y) + (2 : ℝ) • (xh - x₀))) ≤
      softWeight β (w xh) (w y) * Real.sqrt (f xh) := by
  set aff : Plane → Plane := fun x' => lam • x' + (1 - lam) • y with haff
  have haffc : ContDiff ℝ ∞ aff := by simp only [haff]; fun_prop
  set P := aff ⁻¹' interior V with hP
  have hPn : P ∈ 𝓝 xh := haffc.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hbar)
  have hΦ : IsSmoothTestFunctionAt (fun x' => ψ (lam • x' + (1 - lam) • y) + ‖x' - x₀‖ ^ 2) xh := by
    refine ⟨P, hPn, ?_⟩
    exact ((hψV.mono interior_subset).comp haffc.contDiffOn (fun x hx => hx)).add
      (contDiff_dist_sq x₀).contDiffOn
  have hψd : DifferentiableAt ℝ ψ (lam • xh + (1 - lam) • y) :=
    (isSmoothTestFunctionAt_of_mem_interior hψV hbar).differentiableAt
  have hc := softMin_contact hw hH hβ hxh hΦ hr hmax
  rw [gradient_coordinateTest hψd] at hc
  have hμ := (softWeight_pos (β := β) (w xh) (w y)).le
  calc Real.sqrt (H (lam • gradient ψ (lam • xh + (1 - lam) • y) + (2 : ℝ) • (xh - x₀)))
      ≤ Real.sqrt (softWeight β (w xh) (w y) ^ 2 * f xh) := Real.sqrt_le_sqrt hc
    _ = softWeight β (w xh) (w y) * Real.sqrt (f xh) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ]

end InverseRootExistence

end ParetoPeeling
