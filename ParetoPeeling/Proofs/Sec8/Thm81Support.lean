import ParetoPeeling.Proofs.Sec8.Thm81Domain

/-! The elementary exponent separation in the thin-domain reduction. -/

open scoped BigOperators InnerProductSpace Topology

namespace ParetoPeeling.Thm81

/-- A sixth power makes the one-half and one-third powers into cubes and squares. -/
theorem thinExponentSeparation_holds : ThinExponentSeparation := by
  intro c κ hc hκ
  let a : ℝ := c ^ (1 / (4 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  let t : ℝ := min (1 / 2) (κ / (2 * a))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hκ (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hta : a * t < κ := by
    have h := min_le_right (1 / 2 : ℝ) (κ / (2 * a))
    dsimp only [t] at h ⊢
    have h' := mul_le_mul_of_nonneg_left h (le_of_lt ha)
    have : a * (κ / (2 * a)) = κ / 2 := by field_simp
    rw [this] at h'
    linarith
  refine ⟨t ^ 6, pow_pos ht _, pow_lt_one₀ (le_of_lt ht) ht1 (by norm_num), ?_⟩
  have hsqrt : Real.sqrt (t ^ 6) = t ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (le_of_lt ht)]
    norm_num
  have hcbrt : (t ^ 6) ^ (1 / (3 : ℝ)) = t ^ 2 := by
    rw [← Real.rpow_natCast_mul (le_of_lt ht)]
    norm_num
  rw [hsqrt, hcbrt]
  change a * t ^ 3 < κ * t ^ 2
  have h := mul_lt_mul_of_pos_right hta (pow_pos ht 2)
  nlinarith

/-- The candidate profile for the three-dimensional Dirichlet problem. -/
noncomputable def thinProfile (δ c : ℝ) (x : Space3) : ℝ :=
  c ^ (1 / (4 : ℝ)) * min
    (Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|)))
    (1 - |x 2|)

/-- The profile is continuous on the whole space. -/
theorem continuous_thinProfile (δ c : ℝ) : Continuous (thinProfile δ c) := by
  unfold thinProfile
  fun_prop

/-- The proposed profile has the required center value. -/
theorem thinProfile_zero {δ c : ℝ} (hδ : δ ≤ 1) :
    thinProfile δ c 0 = c ^ (1 / (4 : ℝ)) * Real.sqrt δ := by
  have hs : Real.sqrt δ ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hδ
  simp [thinProfile, min_eq_left hs]

/-- A thin domain of width less than one is bounded in the Euclidean topology. -/
theorem thinDomain_bounded {δ : ℝ} (hδ : δ < 1) :
    Bornology.IsBounded (thinDomain δ) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, ?_⟩
  intro x hx
  have ha := abs_lt.mp (lt_trans hx.1 hδ)
  have hb := abs_lt.mp hx.2.1
  have hz := abs_lt.mp hx.2.2
  have h0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> linarith
  have h1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := by constructor <;> linarith
  have h0sq : (x 0) ^ 2 ≤ 1 := by nlinarith
  have h1sq : (x 1) ^ 2 ≤ 1 := by nlinarith
  have h2sq : (x 2) ^ 2 ≤ 1 := by nlinarith
  have hn := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hn
  change ‖x‖ ^ 2 = (x 0) ^ 2 + ((x 1) ^ 2 + ((x 2) ^ 2 + 0)) at hn
  have hn0 := norm_nonneg x
  nlinarith

/-- The thin diamond prism satisfies all hypotheses on the domain. -/
theorem thinDomainAdmissible_holds : ThinDomainAdmissible := by
  intro δ hδ hδ1
  exact ⟨isOpen_thinDomain δ, thinDomain_bounded hδ1,
    thinDomain_paretoEfficient hδ⟩

/-- The proposed profile satisfies the classical zero boundary condition. -/
theorem thinProfile_eq_zero_on_frontier (δ c : ℝ) (x : Space3)
    (hx : x ∈ frontier (thinDomain δ)) : thinProfile δ c x = 0 := by
  have hbounds := closure_thinDomain_subset_closedThinDomain δ (frontier_subset_closure hx)
  have hnot : x ∉ thinDomain δ := by
    intro hin
    have hi : x ∈ interior (thinDomain δ) := by
      rw [(isOpen_thinDomain δ).interior_eq]
      exact hin
    exact Set.disjoint_left.mp disjoint_interior_frontier hi hx
  have hface : |x 0 - x 1| = δ ∨ |x 0 + x 1| = 1 ∨ |x 2| = 1 := by
    by_contra hn
    push Not at hn
    apply hnot
    exact ⟨lt_of_le_of_ne hbounds.1 hn.1, lt_of_le_of_ne hbounds.2.1 hn.2.1,
      lt_of_le_of_ne hbounds.2.2 hn.2.2⟩
  unfold thinProfile
  rcases hface with ha | hb | hz
  · rw [ha, sub_self, zero_mul, Real.sqrt_zero, min_eq_left (by linarith [hbounds.2.2]), mul_zero]
  · rw [hb, sub_self, mul_zero, Real.sqrt_zero, min_eq_left (by linarith [hbounds.2.2]), mul_zero]
  · rw [hz, sub_self, min_eq_right (Real.sqrt_nonneg _), mul_zero]

/-- The quartic occurring in the three-dimensional ℓ∞ Hamiltonian. -/
def diamondQuartic (a b z : ℝ) : ℝ :=
  a ^ 4 + b ^ 4 + z ^ 4 - 2 * (a ^ 2 * b ^ 2 + b ^ 2 * z ^ 2 + z ^ 2 * a ^ 2)

/-- A convex combination of a diamond slope and a vertical slope is admissible
for the quartic subsolution inequality. -/
theorem diamondQuartic_mix_le_one {a b θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hab : |a ^ 2 - b ^ 2| ≤ 1) :
    diamondQuartic (θ * a) (θ * b) (1 - θ) ≤ 1 := by
  have hd : (a ^ 2 - b ^ 2) ^ 2 ≤ 1 := by
    have hh := abs_le.mp hab
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2 - 1), sq_nonneg (a ^ 2 - b ^ 2 + 1)]
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  have hη : 0 ≤ 1 - θ := by linarith
  have hη1 : 1 - θ ≤ 1 := by linarith
  have hη2 : (1 - θ) ^ 2 ≤ 1 - θ := by nlinarith
  have hθ4 : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg (θ ^ 2)]
  have hη4 : (1 - θ) ^ 4 ≤ (1 - θ) ^ 2 := by
    nlinarith [sq_nonneg ((1 - θ) ^ 2)]
  have hmul : θ ^ 4 * (a ^ 2 - b ^ 2) ^ 2 ≤ θ ^ 4 := by
    nlinarith [mul_nonneg (pow_nonneg hθ 4) (sub_nonneg.mpr hd)]
  have hcross : 0 ≤ 2 * θ ^ 2 * (1 - θ) ^ 2 * (a ^ 2 + b ^ 2) := by positivity
  have heq : diamondQuartic (θ * a) (θ * b) (1 - θ) =
      θ ^ 4 * (a ^ 2 - b ^ 2) ^ 2 + (1 - θ) ^ 4 -
        2 * θ ^ 2 * (1 - θ) ^ 2 * (a ^ 2 + b ^ 2) := by
    simp only [diamondQuartic]
    ring
  rw [heq]
  linarith

/-- The derivatives of a smooth branch of the geometric-mean profile lie on
the unit quartic level set. -/
theorem diamondQuartic_geometric_mean (A B σ τ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    diamondQuartic ((σ * B + τ * A) / (2 * Real.sqrt (A * B)))
      ((σ * B - τ * A) / (2 * Real.sqrt (A * B))) 0 = 1 := by
  have hs : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA hB)
  have hs2 : Real.sqrt (A * B) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA.le hB.le)
  have hsne : (2 * Real.sqrt (A * B)) ≠ 0 := by positivity
  have hdiff : ((σ * B + τ * A) / (2 * Real.sqrt (A * B))) ^ 2 -
      ((σ * B - τ * A) / (2 * Real.sqrt (A * B))) ^ 2 = σ * τ := by
    have hs2' : Real.sqrt (B * A) ^ 2 = A * B := by simpa [mul_comm] using hs2
    have hm := congrArg (fun q : ℝ => σ * τ * q) hs2'
    field_simp
    nlinarith [hm]
  have hsq : (σ * τ) ^ 2 = 1 := by
    calc
      (σ * τ) ^ 2 = σ ^ 2 * τ ^ 2 := by ring
      _ = 1 := by rw [hσ, hτ]; norm_num
  have hid (a b : ℝ) : diamondQuartic a b 0 = (a ^ 2 - b ^ 2) ^ 2 := by
    simp only [diamondQuartic]
    ring
  rw [hid, hdiff, hsq]

/-- One smooth branch of the geometric-mean part of the profile. -/
noncomputable def smoothDiamondBranch (δ σ τ : ℝ) (x : Space3) : ℝ :=
  Real.sqrt ((δ - σ * (x 0 - x 1)) * (1 - τ * (x 0 + x 1)))

/-- Each smooth sign branch lies above the geometric-mean profile inside the
thin domain. -/
theorem geometricMean_le_smoothDiamondBranch {δ σ τ : ℝ} {x : Space3}
    (hx : x ∈ thinDomain δ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|)) ≤
      smoothDiamondBranch δ σ τ x := by
  have hs : σ * (x 0 - x 1) ≤ |x 0 - x 1| := by
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
    · exact le_abs_self _
    · exact neg_le_abs _
  have ht : τ * (x 0 + x 1) ≤ |x 0 + x 1| := by
    rcases hτ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
    · exact le_abs_self _
    · exact neg_le_abs _
  have ha : 0 ≤ δ - |x 0 - x 1| := by linarith [hx.1]
  have hb : 0 ≤ 1 - |x 0 + x 1| := by linarith [hx.2.1]
  unfold smoothDiamondBranch
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (by linarith) (by linarith) hb (by linarith)

/-- At each point the geometric-mean profile agrees with one sign branch. -/
theorem geometricMean_eq_smoothDiamondBranch (δ : ℝ) (x : Space3) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|)) =
        smoothDiamondBranch δ σ τ x := by
  let σ : ℝ := if 0 ≤ x 0 - x 1 then 1 else -1
  let τ : ℝ := if 0 ≤ x 0 + x 1 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]
    split_ifs <;> simp
  have hτ : τ = 1 ∨ τ = -1 := by
    dsimp [τ]
    split_ifs <;> simp
  have hs : σ * (x 0 - x 1) = |x 0 - x 1| := by
    dsimp [σ]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have ht : τ * (x 0 + x 1) = |x 0 + x 1| := by
    dsimp [τ]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  exact ⟨σ, τ, hσ, hτ, by simp only [smoothDiamondBranch, hs, ht]⟩

/-- A branch is differentiable wherever both geometric-mean factors are positive. -/
theorem differentiableAt_smoothDiamondBranch (δ σ τ : ℝ) (x : Space3)
    (hA : 0 < δ - σ * (x 0 - x 1)) (hB : 0 < 1 - τ * (x 0 + x 1)) :
    DifferentiableAt ℝ (smoothDiamondBranch δ σ τ) x := by
  have d0 : HasFDerivAt (fun y : Space3 => y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have d1 : HasFDerivAt (fun y : Space3 => y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have da := (hasFDerivAt_const δ x).sub ((d0.sub d1).const_mul σ)
  have db := (hasFDerivAt_const (1 : ℝ) x).sub ((d0.add d1).const_mul τ)
  exact ((da.mul db).sqrt (ne_of_gt (mul_pos hA hB))).differentiableAt

/-- The first derivatives of a positive smooth branch in the original coordinates. -/
theorem gradient_smoothDiamondBranch (δ σ τ : ℝ) (x : Space3)
    (hA : 0 < δ - σ * (x 0 - x 1)) (hB : 0 < 1 - τ * (x 0 + x 1)) :
    let A := δ - σ * (x 0 - x 1)
    let B := 1 - τ * (x 0 + x 1)
    gradient (smoothDiamondBranch δ σ τ) x 0 = -(σ * B + τ * A) / (2 * Real.sqrt (A * B)) ∧
    gradient (smoothDiamondBranch δ σ τ) x 1 = (σ * B - τ * A) / (2 * Real.sqrt (A * B)) ∧
    gradient (smoothDiamondBranch δ σ τ) x 2 = 0 := by
  dsimp only
  have d0 : HasFDerivAt (fun y : Space3 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have d1 : HasFDerivAt (fun y : Space3 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have da := (hasFDerivAt_const δ x).sub ((d0.sub d1).const_mul σ)
  have db := (hasFDerivAt_const (1 : ℝ) x).sub ((d0.add d1).const_mul τ)
  have hd := (da.mul db).sqrt (ne_of_gt (mul_pos hA hB))
  have hk : fderiv ℝ (smoothDiamondBranch δ σ τ) x = _ := hd.fderiv
  have coord (i : Fin 3) : gradient (smoothDiamondBranch δ σ τ) x i =
      fderiv ℝ (smoothDiamondBranch δ σ τ) x (EuclideanSpace.single i 1) := by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space3)
      (y := fderiv ℝ (smoothDiamondBranch δ σ τ) x) (x := EuclideanSpace.single i 1)
    change ((InnerProductSpace.toDual ℝ Space3).symm
      (fderiv ℝ (smoothDiamondBranch δ σ τ) x)) i = _
    simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using h
  constructor
  · rw [coord, hk]
    simp
    ring
  constructor
  · rw [coord, hk]
    simp
    ring
  · rw [coord, hk]
    simp

private theorem bool_functions_fin_three :
    (Finset.univ : Finset (Fin 3 → Bool)) =
      {![false, false, false], ![false, false, true], ![false, true, false],
       ![false, true, true], ![true, false, false], ![true, false, true],
       ![true, true, false], ![true, true, true]} := by
  decide

/-- All six three-dimensional cone products give the same quartic. -/
theorem linfHamiltonian_three_eq (p : Space3) :
    HigherDim.linfHamiltonian p = diamondQuartic (p 0) (p 1) (p 2) := by
  have hp (ks : Fin 3 × Bool) :
      (∏ ε ∈ (Finset.univ.filter fun ε : Fin 3 → Bool => ε ks.1 = ks.2),
        ⟪p, HigherDim.cubeVertex ε⟫_ℝ) = diamondQuartic (p 0) (p 1) (p 2) := by
    rcases ks with ⟨k, s⟩
    fin_cases k <;> cases s <;>
      simp (disch := decide) [Finset.prod_filter, bool_functions_fin_three, HigherDim.cubeVertex,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
        diamondQuartic] <;> ring
  unfold HigherDim.linfHamiltonian
  have hrange : Set.range (fun ks : Fin 3 × Bool =>
      ∏ ε ∈ (Finset.univ.filter fun ε : Fin 3 → Bool => ε ks.1 = ks.2),
        ⟪p, HigherDim.cubeVertex ε⟫_ℝ) =
      {diamondQuartic (p 0) (p 1) (p 2)} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ks, rfl⟩
      exact hp ks
    · intro hx
      exact ⟨(0, false), by rw [hp]; exact hx.symm⟩
  rw [hrange, csSup_singleton]

/-- The three-dimensional ℓ∞ Hamiltonian is homogeneous of degree four. -/
theorem linfHamiltonian_three_smul (a : ℝ) (p : Space3) :
    HigherDim.linfHamiltonian (a • p) = a ^ 4 * HigherDim.linfHamiltonian p := by
  rw [linfHamiltonian_three_eq, linfHamiltonian_three_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, diamondQuartic]
  ring

/-- A differentiable lower test has the same gradient as the function it touches. -/
theorem gradient_eq_of_lower_test {f ψ : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ x)
    (r : ℝ) (hr : 0 < r) (htouch : ∀ y ∈ Metric.closedBall x r, ψ y ≤ f y)
    (hvalue : ψ x = f x) : gradient ψ x = gradient f x := by
  have hmin : IsLocalMin (fun y => f y - ψ y) x := by
    filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
    change f x - ψ x ≤ f y - ψ y
    rw [hvalue, sub_self]
    exact sub_nonneg.mpr (htouch y hy)
  have hzero := hmin.fderiv_eq_zero
  change fderiv ℝ (f - ψ) x = 0 at hzero
  rw [fderiv_sub hf hψ] at hzero
  have heq : fderiv ℝ f x = fderiv ℝ ψ x := sub_eq_zero.mp hzero
  simp only [gradient, heq]

/-- A positive smooth branch solves the three-dimensional quartic equation
classically when its two signs are unit signs. -/
theorem linfHamiltonian_gradient_smoothDiamondBranch (δ σ τ : ℝ) (x : Space3)
    (hA : 0 < δ - σ * (x 0 - x 1)) (hB : 0 < 1 - τ * (x 0 + x 1))
    (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    HigherDim.linfHamiltonian (gradient (smoothDiamondBranch δ σ τ) x) = 1 := by
  obtain ⟨h0, h1, h2⟩ := gradient_smoothDiamondBranch δ σ τ x hA hB
  rw [linfHamiltonian_three_eq, h0, h1, h2]
  have heven (a b : ℝ) : diamondQuartic (-a) b 0 = diamondQuartic a b 0 := by
    simp [diamondQuartic]
    ring
  rw [neg_div, heven]
  exact diamondQuartic_geometric_mean _ _ σ τ hA hB hσ hτ

/-- A smooth function touching a profile from below also touches any local
majorant which agrees with the profile at the contact point. -/
theorem gradient_eq_of_lower_test_local_majorant {f g ψ : Space3 → ℝ} {x : Space3}
    (hg : DifferentiableAt ℝ g x) (hψ : DifferentiableAt ℝ ψ x)
    (hmajor : ∀ᶠ y in 𝓝 x, f y ≤ g y) (hvalue : f x = g x)
    (r : ℝ) (hr : 0 < r) (htouch : ∀ y ∈ Metric.closedBall x r, ψ y ≤ f y)
    (hcontact : ψ x = f x) : gradient ψ x = gradient g x := by
  have hmin : IsLocalMin (fun y => g y - ψ y) x := by
    filter_upwards [hmajor, Metric.closedBall_mem_nhds x hr] with y hy hyball
    change g x - ψ x ≤ g y - ψ y
    rw [hcontact, hvalue, sub_self]
    exact sub_nonneg.mpr ((htouch y hyball).trans hy)
  have hzero := hmin.fderiv_eq_zero
  change fderiv ℝ (g - ψ) x = 0 at hzero
  rw [fderiv_sub hg hψ] at hzero
  have heq : fderiv ℝ g x = fderiv ℝ ψ x := sub_eq_zero.mp hzero
  simp only [gradient, heq]

/-- Multiplying a differentiable branch scales its gradient. -/
theorem gradient_const_mul_branch (a : ℝ) {f : Space3 → ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => a * f y) x = a • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul hf]
  simp

/-- A positive fourth-root scaling converts the unit equation into the
constant-right-hand-side equation. -/
theorem linfHamiltonian_gradient_scaled_branch {c : ℝ} (hc : 0 < c)
    {f : Space3 → ℝ} {x : Space3} (hf : DifferentiableAt ℝ f x)
    (hH : HigherDim.linfHamiltonian (gradient f x) = 1) :
    HigherDim.linfHamiltonian (gradient (fun y => c ^ (1 / (4 : ℝ)) * f y) x) = c := by
  rw [gradient_const_mul_branch _ hf, linfHamiltonian_three_smul, hH, mul_one]
  simpa using (Real.rpow_inv_natCast_pow (le_of_lt hc) (by norm_num : (4 : ℕ) ≠ 0))

/-- The affine top and bottom branches also solve the unit equation. -/
theorem linfHamiltonian_gradient_vertical_branch (σ : ℝ) (x : Space3)
    (hσ : σ = 1 ∨ σ = -1) :
    HigherDim.linfHamiltonian (gradient (fun y : Space3 => 1 - σ * y 2) x) = 1 := by
  have d2 : HasFDerivAt (fun y : Space3 => y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hd := (hasFDerivAt_const (1 : ℝ) x).sub (d2.const_mul σ)
  have hk : fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x = _ := hd.fderiv
  have coord (i : Fin 3) : gradient (fun y : Space3 => 1 - σ * y 2) x i =
      fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x (EuclideanSpace.single i 1) := by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space3)
      (y := fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x)
      (x := EuclideanSpace.single i 1)
    change ((InnerProductSpace.toDual ℝ Space3).symm
      (fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x)) i = _
    simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using h
  rw [linfHamiltonian_three_eq, coord 0, coord 1, coord 2, hk]
  rcases hσ with rfl | rfl <;> norm_num [diamondQuartic, Fin.ext_iff]

/-- The profile is a viscosity supersolution: a lower test touches one of
its smooth active branches from below. -/
theorem thinProfile_viscositySupersolution (δ c : ℝ) (hc : 0 < c) :
    HigherDim.IsViscositySupersolution HigherDim.linfHamiltonian c
      (thinDomain δ) (thinProfile δ c) := by
  constructor
  · exact (continuous_thinProfile δ c).continuousOn.lowerSemicontinuousOn
  intro x hx ψ hψ ⟨r, hr, htouch, hcontact⟩
  obtain ⟨V, hV, hsmooth⟩ := hψ
  have hψdiff : DifferentiableAt ℝ ψ x :=
    (hsmooth.contDiffAt hV).differentiableAt (by simp)
  have ha : 0 ≤ c ^ (1 / (4 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos hc _)
  by_cases hcase : Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|)) ≤ 1 - |x 2|
  · obtain ⟨σ, τ, hσ, hτ, heq⟩ := geometricMean_eq_smoothDiamondBranch δ x
    have hσle : σ * (x 0 - x 1) ≤ |x 0 - x 1| := by
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
      · exact le_abs_self _
      · exact neg_le_abs _
    have hτle : τ * (x 0 + x 1) ≤ |x 0 + x 1| := by
      rcases hτ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
      · exact le_abs_self _
      · exact neg_le_abs _
    have hA : 0 < δ - σ * (x 0 - x 1) := by linarith [hx.1]
    have hB : 0 < 1 - τ * (x 0 + x 1) := by linarith [hx.2.1]
    have hsd := differentiableAt_smoothDiamondBranch δ σ τ x hA hB
    have hbranch : DifferentiableAt ℝ
        (fun y => c ^ (1 / (4 : ℝ)) * smoothDiamondBranch δ σ τ y) x :=
      hsd.const_mul _
    have hmajor : ∀ᶠ y in 𝓝 x, thinProfile δ c y ≤
        c ^ (1 / (4 : ℝ)) * smoothDiamondBranch δ σ τ y := by
      filter_upwards [(isOpen_thinDomain δ).mem_nhds hx] with y hy
      exact mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (geometricMean_le_smoothDiamondBranch hy hσ hτ)) ha
    have hvalue : thinProfile δ c x =
        c ^ (1 / (4 : ℝ)) * smoothDiamondBranch δ σ τ x := by
      unfold thinProfile
      rw [min_eq_left hcase, heq]
    have hgrad := gradient_eq_of_lower_test_local_majorant hbranch hψdiff hmajor
      hvalue r hr htouch hcontact
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
    rw [hgrad, linfHamiltonian_gradient_scaled_branch hc hsd
      (linfHamiltonian_gradient_smoothDiamondBranch δ σ τ x hA hB hσ2 hτ2)]
  · let σ : ℝ := if 0 ≤ x 2 then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
    have hσeq : σ * x 2 = |x 2| := by
      dsimp [σ]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hσle (y : Space3) : σ * y 2 ≤ |y 2| := by
      rcases hσ with h | h <;> rw [h] <;> simp only [one_mul, neg_one_mul]
      · exact le_abs_self _
      · exact neg_le_abs _
    have hd : DifferentiableAt ℝ (fun y : Space3 => 1 - σ * y 2) x := by
      exact (differentiableAt_const _).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).differentiableAt).const_mul σ)
    have hbranch : DifferentiableAt ℝ
        (fun y : Space3 => c ^ (1 / (4 : ℝ)) * (1 - σ * y 2)) x := hd.const_mul _
    have hmajor : ∀ᶠ y in 𝓝 x, thinProfile δ c y ≤
        c ^ (1 / (4 : ℝ)) * (1 - σ * y 2) := by
      filter_upwards [] with y
      apply mul_le_mul_of_nonneg_left _ ha
      exact (min_le_right _ _).trans (by linarith [hσle y])
    have hvalue : thinProfile δ c x = c ^ (1 / (4 : ℝ)) * (1 - σ * x 2) := by
      simp only [thinProfile, min_eq_right (le_of_not_ge hcase), hσeq]
    have hgrad := gradient_eq_of_lower_test_local_majorant hbranch hψdiff hmajor
      hvalue r hr htouch hcontact
    rw [hgrad, linfHamiltonian_gradient_scaled_branch hc hd
      (linfHamiltonian_gradient_vertical_branch σ x hσ)]

/-- A vertical slope inside the convex combination also satisfies the
quartic subsolution inequality. -/
theorem diamondQuartic_mix_le_one_of_abs_le {a b z θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hab : |a ^ 2 - b ^ 2| ≤ 1)
    (hz : |z| ≤ 1 - θ) : diamondQuartic (θ * a) (θ * b) z ≤ 1 := by
  have hd : (a ^ 2 - b ^ 2) ^ 2 ≤ 1 := by
    have hh := abs_le.mp hab
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2 - 1), sq_nonneg (a ^ 2 - b ^ 2 + 1)]
  have hη : 0 ≤ 1 - θ := by linarith
  have hz2 : z ^ 2 ≤ (1 - θ) ^ 2 := by
    have hh := abs_le.mp hz
    nlinarith [sq_nonneg (z + (1 - θ)), sq_nonneg (z - (1 - θ))]
  have hz4 : z ^ 4 ≤ (1 - θ) ^ 4 := by
    nlinarith [sq_nonneg (z ^ 2), sq_nonneg ((1 - θ) ^ 2),
      mul_nonneg (sub_nonneg.mpr hz2) (add_nonneg (sq_nonneg z) (sq_nonneg (1 - θ)))]
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  have hη2 : (1 - θ) ^ 2 ≤ 1 - θ := by nlinarith
  have hθ4 : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg (θ ^ 2)]
  have hη4 : (1 - θ) ^ 4 ≤ (1 - θ) ^ 2 := by nlinarith [sq_nonneg ((1 - θ) ^ 2)]
  have hmul : θ ^ 4 * (a ^ 2 - b ^ 2) ^ 2 ≤ θ ^ 4 := by
    nlinarith [mul_nonneg (pow_nonneg hθ 4) (sub_nonneg.mpr hd)]
  have hcross : 0 ≤ 2 * θ ^ 2 * z ^ 2 * (a ^ 2 + b ^ 2) := by positivity
  have heq : diamondQuartic (θ * a) (θ * b) z =
      θ ^ 4 * (a ^ 2 - b ^ 2) ^ 2 + z ^ 4 -
        2 * θ ^ 2 * z ^ 2 * (a ^ 2 + b ^ 2) := by
    simp only [diamondQuartic]
    ring
  rw [heq]
  linarith

/-- A strict inequality between derivatives persists immediately to the right
of a point where the function values are ordered. -/
theorem eventually_lt_right_of_deriv_lt {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hvalue : f 0 ≤ g 0) (hderiv : a < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < g t := by
  have hlim := (hg.sub hf).tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t⁻¹ * ((g t - f t) - (g 0 - f 0)) := by
    have h := hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hderiv))
    simpa only [zero_add, smul_eq_mul, Pi.sub_apply] using h
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht htpos
  have hdiff : 0 < (g t - f t) - (g 0 - f 0) :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht
  linarith

/-- At a local upper test of a finite minimum, every direction has an active
branch with no larger directional derivative than the test function. -/
theorem active_branch_directional_derivative_le {ι : Type*} [Finite ι]
    (g : ι → Space3 → ℝ) {w ψ : Space3 → ℝ} {x d : Space3}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hψ : DifferentiableAt ℝ ψ x)
    (henv : ∀ᶠ y in 𝓝 x, (∀ i, w y ≤ g i y) ∧ ∃ i, w y = g i y)
    (htouch : ∀ᶠ y in 𝓝 x, w y ≤ ψ y) (hcontact : ψ x = w x) :
    ∃ i, g i x = w x ∧ fderiv ℝ (g i) x d ≤ fderiv ℝ ψ x d := by
  have henvx := mem_of_mem_nhds henv
  have hle (i : ι) : ψ x ≤ g i x := by rw [hcontact]; exact henvx.1 i
  have hlineDeriv : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    have hd : HasDerivAt (fun t : ℝ => t • d) d 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const d
    exact hd.const_add x
  have hline : Filter.Tendsto (fun t : ℝ => x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x + t • d) := by fun_prop
    have hh := (hcont.continuousAt : ContinuousAt (fun t : ℝ => x + t • d) 0).tendsto
    simpa using hh.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  by_contra hno
  have hdir (i : ι) (hi : g i x = w x) : fderiv ℝ ψ x d < fderiv ℝ (g i) x d := by
    exact lt_of_not_ge (fun h => hno ⟨i, hi, h⟩)
  have heach (i : ι) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ (x + t • d) < g i (x + t • d) := by
    by_cases heq : g i x = w x
    · have hψat : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • d) := by simpa using hψ.hasFDerivAt
      have hgat : HasFDerivAt (g i) (fderiv ℝ (g i) x) (x + (0 : ℝ) • d) := by
        simpa using (hg i).hasFDerivAt
      have hψ' := hψat.comp_hasDerivAt 0 hlineDeriv
      have hg' := hgat.comp_hasDerivAt 0 hlineDeriv
      have hv : (ψ ∘ fun t : ℝ => x + t • d) 0 ≤ (g i ∘ fun t : ℝ => x + t • d) 0 := by
        simpa using hle i
      simpa only [Function.comp_apply] using eventually_lt_right_of_deriv_lt hψ' hg' hv (hdir i heq)
    · have hstrict : ψ x < g i x := lt_of_le_of_ne (hle i) (by simpa [hcontact] using Ne.symm heq)
      exact hline.eventually ((hψ.continuousAt.eventually_lt (hg i).continuousAt) hstrict)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ψ (x + t • d) < g i (x + t • d) :=
    Filter.eventually_all.mpr heach
  obtain ⟨t, htall, htenv, httouch⟩ := (hall.and ((hline.eventually henv).and (hline.eventually htouch))).exists
  obtain ⟨i, hi⟩ := htenv.2
  have := htall i
  rw [← hi] at this
  linarith

/-- The gradient of an upper test of a finite minimum belongs to the convex
hull of the gradients of the active branches. -/
theorem upper_test_gradient_mem_convexHull_active {ι : Type*} [Finite ι]
    (g : ι → Space3 → ℝ) {w ψ : Space3 → ℝ} {x : Space3}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hψ : DifferentiableAt ℝ ψ x)
    (henv : ∀ᶠ y in 𝓝 x, (∀ i, w y ≤ g i y) ∧ ∃ i, w y = g i y)
    (htouch : ∀ᶠ y in 𝓝 x, w y ≤ ψ y) (hcontact : ψ x = w x) :
    gradient ψ x ∈ convexHull ℝ {p | ∃ i, g i x = w x ∧ p = gradient (g i) x} := by
  let active : Set Space3 := {p | ∃ i, g i x = w x ∧ p = gradient (g i) x}
  have hfinite : active.Finite := (Set.finite_range fun i => gradient (g i) x).subset (by
    rintro p ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩)
  by_contra hnot
  obtain ⟨L, u, hu, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ active) (hfinite.isCompact_convexHull ℝ).isClosed hnot
  let d : Space3 := (InnerProductSpace.toDual ℝ Space3).symm L
  have hdual (f : Space3 → ℝ) : L (gradient f x) = fderiv ℝ f x d := by
    have hh := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space3)
      (y := L) (x := gradient f x)
    change ⟪d, gradient f x⟫_ℝ = L (gradient f x) at hh
    rw [← hh, inner_gradient_right]
    simp
  obtain ⟨i, hi, hd⟩ := active_branch_directional_derivative_le g hg hψ henv htouch hcontact
    (d := d)
  have hmem : gradient (g i) x ∈ convexHull ℝ active := subset_convexHull ℝ active ⟨i, hi, rfl⟩
  have hs := hsep _ hmem
  rw [hdual ψ] at hu
  rw [hdual (g i)] at hs
  linarith

/-- Bounds for convex mixtures of geometric and vertical branch gradients. -/
def diamondSlopeSet (A B : ℝ) : Set Space3 :=
  {p | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    |p 0 + p 1| ≤ θ * A ∧ |p 0 - p 1| ≤ θ * B ∧ |p 2| ≤ 1 - θ}

private theorem abs_weighted_le {a b A B s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : |a| ≤ A) (hb : |b| ≤ B) : |s * a + t * b| ≤ s * A + t * B := by
  calc
    |s * a + t * b| ≤ |s * a| + |t * b| := abs_add_le _ _
    _ = s * |a| + t * |b| := by simp [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * A + t * B := add_le_add (mul_le_mul_of_nonneg_left ha hs)
      (mul_le_mul_of_nonneg_left hb ht)

/-- The slope bounds are stable under convex mixtures. -/
theorem convex_diamondSlopeSet (A B : ℝ) : Convex ℝ (diamondSlopeSet A B) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨θ, hθ, hθ1, hp0, hp1, hp2⟩ := hp
  obtain ⟨η, hη, hη1, hq0, hq1, hq2⟩ := hq
  refine ⟨s * θ + t * η, by positivity, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr hθ1), mul_nonneg ht (sub_nonneg.mpr hη1)]
  · have h := abs_weighted_le hs ht hp0 hq0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    convert h using 1 <;> ring
  · have h := abs_weighted_le hs ht hp1 hq1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    convert h using 1 <;> ring
  · have h := abs_weighted_le hs ht hp2 hq2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    convert h using 1; nlinarith

/-- Every slope satisfying the convex geometric-vertical bounds is a
subsolution slope for the unit quartic equation. -/
theorem linfHamiltonian_le_one_of_mem_diamondSlopeSet {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A * B = 1) {p : Space3} (hp : p ∈ diamondSlopeSet A B) :
    HigherDim.linfHamiltonian p ≤ 1 := by
  obtain ⟨θ, hθ, hθ1, hp0, hp1, hp2⟩ := hp
  have hprod : |p 0 + p 1| * |p 0 - p 1| ≤ θ ^ 2 := by
    calc
      _ ≤ (θ * A) * (θ * B) := mul_le_mul hp0 hp1 (abs_nonneg _) (mul_nonneg hθ hA)
      _ = θ ^ 2 * (A * B) := by ring
      _ = θ ^ 2 := by rw [hAB, mul_one]
  have hdiff : |p 0 ^ 2 - p 1 ^ 2| ≤ θ ^ 2 := by
    have heq : p 0 ^ 2 - p 1 ^ 2 = (p 0 + p 1) * (p 0 - p 1) := by ring
    rw [heq, abs_mul]
    exact hprod
  have hdiff2 : (p 0 ^ 2 - p 1 ^ 2) ^ 2 ≤ θ ^ 4 := by
    have hh := mul_nonneg (sub_nonneg.mpr hdiff)
      (add_nonneg (sq_nonneg θ) (abs_nonneg (p 0 ^ 2 - p 1 ^ 2)))
    nlinarith [sq_abs (p 0 ^ 2 - p 1 ^ 2)]
  have hz2 : p 2 ^ 2 ≤ (1 - θ) ^ 2 := by
    have hh := abs_le.mp hp2
    nlinarith [sq_nonneg (p 2 + (1 - θ)), sq_nonneg (p 2 - (1 - θ))]
  have hz4 : p 2 ^ 4 ≤ (1 - θ) ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz2)
      (add_nonneg (sq_nonneg (p 2)) (sq_nonneg (1 - θ)))]
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  have hη2 : (1 - θ) ^ 2 ≤ 1 - θ := by nlinarith
  have hθ4 : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg (θ ^ 2)]
  have hη4 : (1 - θ) ^ 4 ≤ (1 - θ) ^ 2 := by nlinarith [sq_nonneg ((1 - θ) ^ 2)]
  have hcross : 0 ≤ 2 * (p 2) ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) := by positivity
  rw [linfHamiltonian_three_eq]
  have heq : diamondQuartic (p 0) (p 1) (p 2) =
      ((p 0) ^ 2 - (p 1) ^ 2) ^ 2 + (p 2) ^ 4 -
        2 * (p 2) ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) := by
    simp only [diamondQuartic]
    ring
  rw [heq]
  linarith

/-- An active geometric branch has the same two positive factors as the
absolute-value expression. -/
theorem active_smoothDiamondBranch_factors {δ σ τ : ℝ} {x : Space3}
    (hx : x ∈ thinDomain δ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (heq : Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|)) =
      smoothDiamondBranch δ σ τ x) :
    σ * (x 0 - x 1) = |x 0 - x 1| ∧ τ * (x 0 + x 1) = |x 0 + x 1| := by
  have hs : σ * (x 0 - x 1) ≤ |x 0 - x 1| := by
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
    · exact le_abs_self _
    · exact neg_le_abs _
  have ht : τ * (x 0 + x 1) ≤ |x 0 + x 1| := by
    rcases hτ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
    · exact le_abs_self _
    · exact neg_le_abs _
  have hA : 0 < δ - |x 0 - x 1| := by linarith [hx.1]
  have hB : 0 < 1 - |x 0 + x 1| := by linarith [hx.2.1]
  have hA' : 0 < δ - σ * (x 0 - x 1) := by linarith
  have hB' : 0 < 1 - τ * (x 0 + x 1) := by linarith
  have hprod := (Real.sqrt_inj (mul_nonneg hA.le hB.le) (mul_nonneg hA'.le hB'.le)).mp heq
  constructor
  · by_contra h
    have hlt : σ * (x 0 - x 1) < |x 0 - x 1| := lt_of_le_of_ne hs h
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hA.le,
      mul_pos (sub_pos.mpr hlt) hB]
  · by_contra h
    have hlt : τ * (x 0 + x 1) < |x 0 + x 1| := lt_of_le_of_ne ht h
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hB.le,
      mul_pos (sub_pos.mpr hlt) hA]

/-- Coordinate form of the gradient of a vertical affine branch. -/
theorem gradient_vertical_branch (σ : ℝ) (x : Space3) :
    gradient (fun y : Space3 => 1 - σ * y 2) x 0 = 0 ∧
    gradient (fun y : Space3 => 1 - σ * y 2) x 1 = 0 ∧
    gradient (fun y : Space3 => 1 - σ * y 2) x 2 = -σ := by
  have d2 : HasFDerivAt (fun y : Space3 => y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hd := (hasFDerivAt_const (1 : ℝ) x).sub (d2.const_mul σ)
  have hk : fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x = _ := hd.fderiv
  have coord (i : Fin 3) : gradient (fun y : Space3 => 1 - σ * y 2) x i =
      fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x (EuclideanSpace.single i 1) := by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space3)
      (y := fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x)
      (x := EuclideanSpace.single i 1)
    change ((InnerProductSpace.toDual ℝ Space3).symm
      (fderiv ℝ (fun y : Space3 => 1 - σ * y 2) x)) i = _
    simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using h
  rw [coord 0, coord 1, coord 2, hk]
  simp [Fin.ext_iff]

/-- The two unit signs used to index the smooth branches. -/
def branchSign (b : Bool) : ℝ := if b then 1 else -1

/-- The four geometric and two vertical branches of the thin profile. -/
noncomputable def thinUnitBranch (δ : ℝ) : (Bool × Bool) ⊕ Bool → Space3 → ℝ
  | .inl (s, t) => smoothDiamondBranch δ (branchSign s) (branchSign t)
  | .inr s => fun y => 1 - branchSign s * y 2

private theorem branchSign_cases (b : Bool) : branchSign b = 1 ∨ branchSign b = -1 := by
  cases b <;> simp [branchSign]

/-- The unit profile is the minimum of the six smooth branches in the domain. -/
theorem thinUnitBranch_envelope {δ : ℝ} {x : Space3} (hx : x ∈ thinDomain δ) :
    (∀ i, thinProfile δ 1 x ≤ thinUnitBranch δ i x) ∧
      ∃ i, thinProfile δ 1 x = thinUnitBranch δ i x := by
  have hunit : thinProfile δ 1 x = min
      (Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|))) (1 - |x 2|) := by
    simp [thinProfile]
  constructor
  · intro i
    cases i with
    | inl st =>
      rcases st with ⟨s, t⟩
      rw [hunit]
      exact (min_le_left _ _).trans
        (geometricMean_le_smoothDiamondBranch hx (branchSign_cases s) (branchSign_cases t))
    | inr s =>
      have hs : branchSign s * x 2 ≤ |x 2| := by
        rcases branchSign_cases s with h | h <;> rw [h] <;> simp only [one_mul, neg_one_mul]
        · exact le_abs_self _
        · exact neg_le_abs _
      rw [hunit]
      exact (min_le_right _ _).trans (by simp only [thinUnitBranch]; linarith)
  · by_cases hcase : Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|)) ≤ 1 - |x 2|
    · obtain ⟨σ, τ, hσ, hτ, heq⟩ := geometricMean_eq_smoothDiamondBranch δ x
      rw [hunit, min_eq_left hcase]
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
      · exact ⟨.inl (true, true), by simpa [thinUnitBranch, branchSign] using heq⟩
      · exact ⟨.inl (true, false), by simpa [thinUnitBranch, branchSign] using heq⟩
      · exact ⟨.inl (false, true), by simpa [thinUnitBranch, branchSign] using heq⟩
      · exact ⟨.inl (false, false), by simpa [thinUnitBranch, branchSign] using heq⟩
    · rw [hunit, min_eq_right (le_of_not_ge hcase)]
      by_cases hz : 0 ≤ x 2
      · exact ⟨.inr true, by simp [thinUnitBranch, branchSign, abs_of_nonneg hz]⟩
      · exact ⟨.inr false, by simp [thinUnitBranch, branchSign, abs_of_neg (lt_of_not_ge hz)]⟩

/-- All six branches are differentiable at interior points. -/
theorem differentiableAt_thinUnitBranch {δ : ℝ} {x : Space3} (hx : x ∈ thinDomain δ)
    (i : (Bool × Bool) ⊕ Bool) : DifferentiableAt ℝ (thinUnitBranch δ i) x := by
  cases i with
  | inl st =>
    rcases st with ⟨s, t⟩
    have hs : branchSign s * (x 0 - x 1) ≤ |x 0 - x 1| := by
      rcases branchSign_cases s with h | h <;> rw [h] <;> simp only [one_mul, neg_one_mul]
      · exact le_abs_self _
      · exact neg_le_abs _
    have ht : branchSign t * (x 0 + x 1) ≤ |x 0 + x 1| := by
      rcases branchSign_cases t with h | h <;> rw [h] <;> simp only [one_mul, neg_one_mul]
      · exact le_abs_self _
      · exact neg_le_abs _
    exact differentiableAt_smoothDiamondBranch δ _ _ x (by linarith [hx.1]) (by linarith [hx.2.1])
  | inr s =>
    exact (differentiableAt_const _).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).differentiableAt).const_mul _)

/-- A single convex slope set contains all branches active at an interior point. -/
theorem active_thinUnitBranch_gradients_in_slopeSet {δ : ℝ} {x : Space3}
    (hx : x ∈ thinDomain δ) : ∃ A B : ℝ, 0 ≤ A ∧ A * B = 1 ∧
      ∀ i, thinUnitBranch δ i x = thinProfile δ 1 x →
        gradient (thinUnitBranch δ i) x ∈ diamondSlopeSet A B := by
  let a : ℝ := δ - |x 0 - x 1|
  let b : ℝ := 1 - |x 0 + x 1|
  let S : ℝ := Real.sqrt (a * b)
  have ha : 0 < a := by dsimp [a]; linarith [hx.1]
  have hb : 0 < b := by dsimp [b]; linarith [hx.2.1]
  have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hS2 : S ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have habs (s : Bool) : |branchSign s| = 1 := by cases s <;> norm_num [branchSign]
  refine ⟨a / S, b / S, div_nonneg ha.le hS.le, ?_, ?_⟩
  · field_simp
    nlinarith [hS2]
  intro i hi
  cases i with
  | inl st =>
    rcases st with ⟨s, t⟩
    let σ := branchSign s
    let τ := branchSign t
    have hσ : σ = 1 ∨ σ = -1 := branchSign_cases s
    have hτ : τ = 1 ∨ τ = -1 := branchSign_cases t
    have heq : Real.sqrt ((δ - |x 0 - x 1|) * (1 - |x 0 + x 1|)) =
        smoothDiamondBranch δ σ τ x := by
      apply le_antisymm (geometricMean_le_smoothDiamondBranch hx hσ hτ)
      change smoothDiamondBranch δ σ τ x = thinProfile δ 1 x at hi
      rw [hi]
      simp only [thinProfile, Real.one_rpow, one_mul]
      exact min_le_left _ _
    obtain ⟨hsa, htb⟩ := active_smoothDiamondBranch_factors hx hσ hτ heq
    have hA : 0 < δ - σ * (x 0 - x 1) := by rw [hsa]; exact ha
    have hB : 0 < 1 - τ * (x 0 + x 1) := by rw [htb]; exact hb
    obtain ⟨h0, h1, h2⟩ := gradient_smoothDiamondBranch δ σ τ x hA hB
    rw [hsa, htb] at h0 h1
    change gradient (smoothDiamondBranch δ σ τ) x ∈ diamondSlopeSet (a / S) (b / S)
    have hsum : gradient (smoothDiamondBranch δ σ τ) x 0 +
        gradient (smoothDiamondBranch δ σ τ) x 1 = -(τ * a / S) := by
      rw [h0, h1]
      dsimp only [a, b, S]
      field_simp
      ring
    have hdiff : gradient (smoothDiamondBranch δ σ τ) x 0 -
        gradient (smoothDiamondBranch δ σ τ) x 1 = -(σ * b / S) := by
      rw [h0, h1]
      dsimp only [a, b, S]
      field_simp
      ring
    refine ⟨1, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [hsum, abs_neg, abs_div, abs_mul, habs t, one_mul,
        abs_of_nonneg ha.le, abs_of_nonneg hS.le]
      simp
    · rw [hdiff, abs_neg, abs_div, abs_mul, habs s, one_mul,
        abs_of_nonneg hb.le, abs_of_nonneg hS.le]
      simp
    · rw [h2]
      norm_num
  | inr s =>
    change gradient (fun y : Space3 => 1 - branchSign s * y 2) x ∈ diamondSlopeSet (a / S) (b / S)
    obtain ⟨h0, h1, h2⟩ := gradient_vertical_branch (branchSign s) x
    refine ⟨0, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h2, habs s]

/-- The unit thin profile is a viscosity subsolution, including at ties. -/
theorem thinProfile_one_viscositySubsolution (δ : ℝ) :
    HigherDim.IsViscositySubsolution HigherDim.linfHamiltonian 1
      (thinDomain δ) (thinProfile δ 1) := by
  constructor
  · exact (continuous_thinProfile δ 1).continuousOn.upperSemicontinuousOn
  intro x hx ψ hψ ⟨r, hr, htouch, hcontact⟩
  obtain ⟨V, hV, hsmooth⟩ := hψ
  have hψdiff : DifferentiableAt ℝ ψ x := (hsmooth.contDiffAt hV).differentiableAt (by simp)
  have henv : ∀ᶠ y in 𝓝 x, (∀ i, thinProfile δ 1 y ≤ thinUnitBranch δ i y) ∧
      ∃ i, thinProfile δ 1 y = thinUnitBranch δ i y := by
    filter_upwards [(isOpen_thinDomain δ).mem_nhds hx] with y hy
    exact thinUnitBranch_envelope hy
  have ht : ∀ᶠ y in 𝓝 x, thinProfile δ 1 y ≤ ψ y := by
    filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
    exact htouch y hy
  have hhull := upper_test_gradient_mem_convexHull_active (thinUnitBranch δ)
    (differentiableAt_thinUnitBranch hx) hψdiff henv ht hcontact
  obtain ⟨A, B, hA, hAB, hactive⟩ := active_thinUnitBranch_gradients_in_slopeSet hx
  apply linfHamiltonian_le_one_of_mem_diamondSlopeSet hA hAB
  apply convexHull_min ?_ (convex_diamondSlopeSet A B) hhull
  rintro p ⟨i, hi, rfl⟩
  exact hactive i hi

/-- Fourth-root scaling gives the subsolution for every positive constant. -/
theorem thinProfile_viscositySubsolution (δ c : ℝ) (hc : 0 < c) :
    HigherDim.IsViscositySubsolution HigherDim.linfHamiltonian c
      (thinDomain δ) (thinProfile δ c) := by
  constructor
  · exact (continuous_thinProfile δ c).continuousOn.upperSemicontinuousOn
  intro x hx ψ hψ ⟨r, hr, htouch, hcontact⟩
  let a : ℝ := c ^ (1 / (4 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have ha4 : a ^ 4 = c := by
    simpa [a] using (Real.rpow_inv_natCast_pow (le_of_lt hc) (by norm_num : (4 : ℕ) ≠ 0))
  have hprofile (y : Space3) : thinProfile δ c y = a * thinProfile δ 1 y := by
    simp [thinProfile, a]
  let φ : Space3 → ℝ := fun y => a⁻¹ * ψ y
  have hφsmooth : HigherDim.IsSmoothTestFunctionAt φ x := by
    obtain ⟨V, hV, hsmooth⟩ := hψ
    refine ⟨V, hV, ?_⟩
    simpa only [φ, smul_eq_mul] using hsmooth.const_smul a⁻¹
  have hφtouch : ∀ y ∈ Metric.closedBall x r, thinProfile δ 1 y ≤ φ y := by
    intro y hy
    have h := mul_le_mul_of_nonneg_left (htouch y hy) (inv_nonneg.mpr ha.le)
    rw [hprofile y] at h
    simpa [φ, ← mul_assoc, ne_of_gt ha] using h
  have hφcontact : φ x = thinProfile δ 1 x := by
    simp [φ, hcontact, hprofile x, ne_of_gt ha]
  have hu := (thinProfile_one_viscositySubsolution δ).2 x hx φ hφsmooth
    ⟨r, hr, hφtouch, hφcontact⟩
  obtain ⟨V, hV, hsmooth⟩ := hφsmooth
  have hφdiff : DifferentiableAt ℝ φ x := (hsmooth.contDiffAt hV).differentiableAt (by simp)
  have hψeq : ψ = fun y => a * φ y := by
    funext y
    simp [φ, ne_of_gt ha]
  rw [hψeq, gradient_const_mul_branch _ hφdiff, linfHamiltonian_three_smul, ha4]
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hu)]

/-- The thin profile solves the Dirichlet problem and has the required value
at the center of the domain. -/
theorem thinDomainViscosityCenter_holds : ThinDomainViscosityCenter := by
  intro δ hδ hδ1 c hc
  refine ⟨thinProfile δ c, ?_, thinProfile_zero hδ1.le⟩
  refine ⟨(continuous_thinProfile δ c).continuousOn, ?_, ?_⟩
  · exact ⟨(continuous_thinProfile δ c).continuousOn,
      thinProfile_viscositySubsolution δ c hc, thinProfile_viscositySupersolution δ c hc⟩
  · exact thinProfile_eq_zero_on_frontier δ c

end ParetoPeeling.Thm81
