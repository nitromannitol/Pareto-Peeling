import ParetoPeeling.Statements.Section1
import ParetoPeeling.Proofs.Sec2.Duality

/-!
# Theorem 1.1, last sentence: properties of the effective Hamiltonian

`thm11Hamiltonian : Thm11HamiltonianStmt`: under
eq. `eq:linear-assumption`, `H̄_φ` is finite, non-negative and continuous (Proposition 2.6, `prop26`), depends only on
`{φ ≤ 1}`, and is neither convex nor coercive.

* Dependence on `{φ ≤ 1}` only: a norm is determined by its unit ball (`PlanarNorm.eq_of_unitBall_eq`).
* Zeros: by Proposition 2.4 (ii) (`prop24`), `H̄_φ(ξ) = 0` whenever `ξ^⊥ ∈ cone(ℰ)`; since `H̄_φ` is even,
  `H̄_φ` vanishes on the lines `ℝ e^⊥`, `e ∈ ℰ` (`effHamiltonian_neg_perp_smul_eq_zero`).
* `ℰ` contains two linearly independent points (Krein-Milman: `{φ ≤ 1} = cl conv(ℰ)` has nonempty interior), so
  every `ξ` is the midpoint of two zeros of `H̄_φ`; a convex `H̄_φ ≥ 0` would vanish identically.
* Under eq. `eq:linear-assumption` there is a `p ∈ 𝒩*`, and `H̄_φ((w_p - v_p)^⊥) ≥ (w_p × v_p)² / |v_p × w_p| > 0`.
  Hence `H̄_φ` is not convex, and it is not coercive since it vanishes on an unbounded line.

The paper states non-convexity without proof ("the Hamiltonian is always non-convex and
non-coercive"); the argument above is ours.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

namespace PlanarNorm

/-- A norm is determined by its unit ball: if `{ψ ≤ 1} = {φ ≤ 1}` then `ψ = φ`. -/
lemma le_of_unitBall_subset {φ ψ : PlanarNorm} (h : {x | φ x ≤ 1} ⊆ {x | ψ x ≤ 1}) (x : Plane) :
    ψ x ≤ φ x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hpos := φ.apply_pos hx
  have hmem : (φ x)⁻¹ • x ∈ {x | φ x ≤ 1} := by
    show φ ((φ x)⁻¹ • x) ≤ 1
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have h1 : ψ ((φ x)⁻¹ • x) ≤ 1 := h hmem
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one] at h1
  exact h1

lemma eq_of_unitBall_eq {φ ψ : PlanarNorm} (h : {x | ψ x ≤ 1} = {x | φ x ≤ 1}) : ψ = φ := by
  have hfun : ∀ x, ψ x = φ x := fun x =>
    le_antisymm (le_of_unitBall_subset h.symm.subset x) (le_of_unitBall_subset h.subset x)
  obtain ⟨ψs, hψ⟩ := ψ
  obtain ⟨φs, hφ⟩ := φ
  congr 1
  ext x
  exact hfun x

variable (φ : PlanarNorm)

/-- `H̄_φ` is even. -/
lemma effHamiltonianE_neg (ξ : Plane) : φ.effHamiltonianE (-ξ) = φ.effHamiltonianE ξ := by
  simp only [effHamiltonianE, inner_neg_left, neg_mul_neg]

lemma effHamiltonian_neg (ξ : Plane) : φ.effHamiltonian (-ξ) = φ.effHamiltonian ξ := by
  rw [effHamiltonian, effHamiltonianE_neg, ← effHamiltonian]

/-- `H̄_φ` vanishes on the line `ℝ e^⊥` for `e ∈ ℰ` (Proposition 2.4 (ii)). -/
lemma effHamiltonian_neg_perp_smul_eq_zero {e : Plane} (he : e ∈ φ.extremeSet) (c : ℝ) :
    φ.effHamiltonian (-perp (c • e)) = 0 := by
  have key : ∀ c : ℝ, 0 ≤ c → φ.effHamiltonian (-perp (c • e)) = 0 := by
    intro c hc
    have hperp : perp (-perp (c • e)) = c • e := by rw [perp_neg, perp_perp, neg_neg]
    have h0 : φ.effHamiltonianE (-perp (c • e)) = 0 :=
      ((prop24 φ).2 _).mpr ⟨c, hc, e, he, hperp⟩
    rw [effHamiltonian, h0, EReal.toReal_zero]
  rcases le_total 0 c with hc | hc
  · exact key c hc
  · have h := key (-c) (neg_nonneg.mpr hc)
    rw [neg_smul, perp_neg, neg_neg] at h
    rw [effHamiltonian_neg]; exact h

/-- The unit ball `{φ ≤ 1}` is convex. -/
lemma convex_unitBall : Convex ℝ {q : Plane | φ q ≤ 1} := by
  intro x hx y hy a b ha hb hab
  show φ (a • x + b • y) ≤ 1
  calc φ (a • x + b • y) ≤ φ (a • x) + φ (b • y) := map_add_le_add _ _ _
    _ = a * φ x + b * φ y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact hx
        · exact hy
    _ = 1 := by rw [mul_one, mul_one, hab]

lemma norm_perp (x : Plane) : ‖perp x‖ = ‖x‖ := by
  have : ‖perp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_coord, norm_sq_eq_coord]; simp only [perp, pt_zero, pt_one]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- The unit ball has two linearly independent extreme points (Krein-Milman). -/
lemma exists_extremeSet_cross_ne_zero :
    ∃ e₁ ∈ φ.extremeSet, ∃ e₂ ∈ φ.extremeSet, cross e₁ e₂ ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨e, he⟩ := φ.isCompact_unitBall.extremePoints_nonempty ⟨0, by simp⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    have hu : (φ (pt 1 0))⁻¹ • pt 1 0 ∈ {q : Plane | φ q ≤ 1} := by
      show φ ((φ (pt 1 0))⁻¹ • pt 1 0) ≤ 1
      have hpos := φ.apply_pos pt_one_zero_ne_zero
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hneg : -((φ (pt 1 0))⁻¹ • pt 1 0) ∈ {q : Plane | φ q ≤ 1} := by
      show φ _ ≤ 1; rw [map_neg_eq_map]; exact hu
    have hseg : (0 : Plane) ∈ openSegment ℝ ((φ (pt 1 0))⁻¹ • pt 1 0) (-((φ (pt 1 0))⁻¹ • pt 1 0)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_neg, add_neg_cancel]⟩
    have h := ((mem_extremePoints.mp he).2 _ hu _ hneg hseg).1
    have hpos := φ.apply_pos pt_one_zero_ne_zero
    have := congrArg (fun x : Plane => x 0) h
    simp only [PiLp.smul_apply, smul_eq_mul, pt_zero, mul_one, PiLp.zero_apply] at this
    exact (inv_ne_zero hpos.ne') this
  -- every extreme point lies on the line `{x | e × x = 0}`, hence so does the unit ball
  have hc : ∀ i : Fin 2, Continuous fun x : Plane => x i := fun i => (EuclideanSpace.proj i).continuous
  have hL : φ.extremeSet ⊆ {x : Plane | cross e x = 0} := fun x hx => hcon e he x hx
  have hLconv : Convex ℝ {x : Plane | cross e x = 0} := by
    intro x hx y hy a b _ _ _
    simp only [mem_setOf_eq, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    linear_combination a * hx + b * hy
  have hLclosed : IsClosed {x : Plane | cross e x = 0} :=
    isClosed_eq (by unfold cross; exact (continuous_const.mul (hc 1)).sub (continuous_const.mul (hc 0)))
      continuous_const
  have hball : {q : Plane | φ q ≤ 1} ⊆ {x : Plane | cross e x = 0} := by
    rw [← closure_convexHull_extremePoints φ.isCompact_unitBall φ.convex_unitBall]
    exact closure_minimal (convexHull_min hL hLconv) hLclosed
  have hpe : perp e ≠ 0 := by
    intro h
    have : ‖perp e‖ = 0 := by rw [h, norm_zero]
    rw [norm_perp, norm_eq_zero] at this
    exact he0 this
  have hpos := φ.apply_pos hpe
  have hu : (φ (perp e))⁻¹ • perp e ∈ {q : Plane | φ q ≤ 1} := by
    show φ ((φ (perp e))⁻¹ • perp e) ≤ 1
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have h : cross e ((φ (perp e))⁻¹ • perp e) = 0 := hball hu
  have hp0 : perp e 0 = -e 1 := by simp [perp]
  have hp1 : perp e 1 = e 0 := by simp [perp]
  have hcross : cross e ((φ (perp e))⁻¹ • perp e) = (φ (perp e))⁻¹ * (e 0 * e 0 + e 1 * e 1) := by
    simp only [cross, PiLp.smul_apply, smul_eq_mul]; rw [hp0, hp1]; ring
  rw [hcross] at h
  have hsq : e 0 * e 0 + e 1 * e 1 = 0 := by
    rcases mul_eq_zero.mp h with h'' | h''
    · exact absurd h'' (inv_ne_zero hpos.ne')
    · exact h''
  rw [← norm_sq_eq_coord, sq_eq_zero_iff, norm_eq_zero] at hsq
  exact he0 hsq

/-- Under eq. `eq:linear-assumption`, `H̄_φ` takes a positive value. -/
lemma exists_effHamiltonian_pos (hφ : φ.HasBoundaryFacet) : ∃ ξ, 0 < φ.effHamiltonian ξ := by
  obtain ⟨p, hp⟩ := φ.hasBoundaryFacet_iff_cornerSet_nonempty.mp hφ
  obtain ⟨-, -, hcr, -⟩ := φ.isFlatConeBasis_flatW_flatV hp
  refine ⟨perp (φ.flatW p - φ.flatV p), ?_⟩
  have h1 : ⟪perp (φ.flatW p - φ.flatV p), φ.flatV p⟫_ℝ = cross (φ.flatW p) (φ.flatV p) := by
    rw [← cross_eq_inner_perp]; unfold cross; simp only [PiLp.sub_apply]; ring
  have h2 : ⟪perp (φ.flatW p - φ.flatV p), φ.flatW p⟫_ℝ = cross (φ.flatW p) (φ.flatV p) := by
    rw [← cross_eq_inner_perp]; unfold cross; simp only [PiLp.sub_apply]; ring
  have hterm : 0 < ⟪perp (φ.flatW p - φ.flatV p), φ.flatV p⟫_ℝ * ⟪perp (φ.flatW p - φ.flatV p), φ.flatW p⟫_ℝ /
      |cross (φ.flatV p) (φ.flatW p)| := by
    rw [h1, h2]
    have hne : cross (φ.flatV p) (φ.flatW p) ≠ 0 := by
      have : cross (φ.flatV p) (φ.flatW p) = -cross (φ.flatW p) (φ.flatV p) := by unfold cross; ring
      rw [this]; exact neg_ne_zero.mpr hcr.ne'
    exact div_pos (mul_pos hcr hcr) (abs_pos.mpr hne)
  have hE : (0 : EReal) < φ.effHamiltonianE (perp (φ.flatW p - φ.flatV p)) := by
    refine lt_of_lt_of_le (EReal.coe_pos.mpr hterm) ?_
    unfold effHamiltonianE
    exact le_max_of_le_left (le_iSup₂_of_le p hp le_rfl)
  exact EReal.toReal_pos hE ((prop26 φ).1 _)

/-- `H̄_φ` is not convex under eq. `eq:linear-assumption` (the paper states this without proof). -/
theorem not_convexOn_effHamiltonian (hφ : φ.HasBoundaryFacet) : ¬ ConvexOn ℝ univ φ.effHamiltonian := by
  intro hconv
  obtain ⟨e₁, he₁, e₂, he₂, hcr⟩ := φ.exists_extremeSet_cross_ne_zero
  obtain ⟨ξ₀, hpos⟩ := φ.exists_effHamiltonian_pos hφ
  -- `ξ₀^⊥ = α e₁ + β e₂`
  set z := perp ξ₀ with hz
  set α := cross z e₂ / cross e₁ e₂
  set β := cross e₁ z / cross e₁ e₂
  have hdecomp : z = α • e₁ + β • e₂ := by
    refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;>
      simp only [α, β, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp <;> unfold cross at hcr ⊢ <;> ring
  have hmid : ξ₀ = (1 / 2 : ℝ) • (-perp ((2 * α) • e₁)) + (1 / 2 : ℝ) • (-perp ((2 * β) • e₂)) := by
    have : perp ((2 * α) • e₁) = (2 * α) • perp e₁ := by
      simpa using perp_add_smul (2 * α) 0 e₁ e₁
    have h' : perp ((2 * β) • e₂) = (2 * β) • perp e₂ := by
      simpa using perp_add_smul (2 * β) 0 e₂ e₂
    have hξ : ξ₀ = -perp z := by rw [hz, perp_perp, neg_neg]
    rw [this, h', hξ, hdecomp, perp_add_smul]
    refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;> ring
  have hle := hconv.2 (mem_univ (-perp ((2 * α) • e₁))) (mem_univ (-perp ((2 * β) • e₂)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hmid, φ.effHamiltonian_neg_perp_smul_eq_zero he₁, φ.effHamiltonian_neg_perp_smul_eq_zero he₂] at hle
  simp only [smul_eq_mul, mul_zero, add_zero] at hle
  linarith

/-- `H̄_φ` is not coercive: it vanishes on an unbounded line. -/
theorem not_tendsto_effHamiltonian_cocompact : ¬ Tendsto φ.effHamiltonian (cocompact Plane) atTop := by
  intro h
  obtain ⟨e, he, e₂, -, hcr⟩ := φ.exists_extremeSet_cross_ne_zero
  have he0 : e ≠ 0 := by rintro rfl; exact hcr (by simp [cross])
  have hev := h.eventually (eventually_ge_atTop (1 : ℝ))
  rw [Filter.Eventually, Filter.mem_cocompact] at hev
  obtain ⟨K, hK, hKs⟩ := hev
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he0
  set t : ℝ := (|R| + 1) / ‖e‖
  have hx : -perp (t • e) ∉ K := by
    intro hxK
    have h1 := hR hxK
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_perp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < t)] at h1
    have : t * ‖e‖ = |R| + 1 := by simp only [t]; field_simp
    linarith [le_abs_self R]
  have h1 : (1 : ℝ) ≤ φ.effHamiltonian (-perp (t • e)) := hKs hx
  rw [φ.effHamiltonian_neg_perp_smul_eq_zero he] at h1
  linarith

end PlanarNorm

/-- **Theorem 1.1, last sentence** (`theorem:pareto-convergence`):
under eq. `eq:linear-assumption`, `H̄_φ` is finite, non-negative and continuous, depends only on `{φ ≤ 1}`, and is
neither convex nor coercive. Unconditional. -/
theorem thm11Hamiltonian : Thm11HamiltonianStmt := fun φ hφ =>
  ⟨(prop26 φ).1, fun ξ => PlanarNorm.zero_le_effHamiltonian ξ, (prop26 φ).2,
    fun ψ h => by rw [PlanarNorm.eq_of_unitBall_eq h], φ.not_convexOn_effHamiltonian hφ,
    φ.not_tendsto_effHamiltonian_cocompact⟩

end ParetoPeeling
