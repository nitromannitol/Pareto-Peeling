import ParetoPeeling.Defs.Plane

/-! # Norm geometry of Section 2.1 and the effective Hamiltonian

Definitions of Section 2.1 ("Geometric Preliminaries") for a norm
`φ : PlanarNorm` on `ℝ²`, and the effective Hamiltonian `H̄_φ` of the Hamilton-Jacobi equation `H̄_φ(Du) = f`
(eq. `eq:effective-hamiltonian`).

* `subdiff g p` — the convex subdifferential `∂g(p)`;
* `PlanarNorm.dualNorm` — the dual norm `φ*`;
* `PlanarNorm.cornerSet` — the corner points `𝒩*` of `{φ* = 1}` (eq. `eq:normball-corners`);
* `PlanarNorm.facetCone` — the facet cones `𝒬_p`;
* `PlanarNorm.IsFlatConeBasis`, `PlanarNorm.flatW`, `PlanarNorm.flatV` — the basis `{w_p, v_p}`
  (eq. `eq:normball-facets`);
* `PlanarNorm.flatCone` — the flat cones `Q_p` (eq. `eq:normball-flat-cones`);
* `PlanarNorm.extremeSet` — the extreme points `ℰ` of `{φ ≤ 1}` (eq. `eq:extreme-points`);
* `PlanarNorm.IsPolyhedral`, `PlanarNorm.IsStrictlyConvexBall` — Definition 2.1 (`def:norms`);
* `PlanarNorm.HasBoundaryFacet` — the main assumption (eq. `eq:linear-assumption`);
* `PlanarNorm.effHamiltonianE`, `PlanarNorm.effHamiltonian` — `H̄_φ` (eq. `eq:effective-hamiltonian`).

The claims of Section 2.1 relating these objects (the equivalence `eq:facets_characterize` between
`𝒩* ≠ ∅` and the main assumption, `𝒬_p = cone(∂φ*(p))`, the existence of `{w_p, v_p}` for `p ∈ 𝒩*`, the
decomposition `eq:decomposition_round_flat`) are NOT built into the definitions; they are proved as results.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- The (convex) subdifferential `∂g(p) = {q | g(p) + ⟨q, r - p⟩ ≤ g(r) for all r}` of a function `g : ℝ² → ℝ`
at `p` (used for `g = φ*`; Rockafellar, Section 23). -/
def subdiff (g : Plane → ℝ) (p : Plane) : Set Plane :=
  {q | ∀ r, g p + ⟪q, r - p⟫_ℝ ≤ g r}

namespace PlanarNorm

variable (φ : PlanarNorm)

/-- The dual norm `φ*(p) = max {⟨p, q⟩ / φ(q) | q ∈ ℝ² \ {0}}`.

Written as a `sSup`; no junk value is hit: the set is nonempty (`ℝ² \ {0} ≠ ∅`) and bounded above, since
`φ ≥ c ‖·‖` for some `c > 0` (equivalence of norms on `ℝ²`), so `⟨p, q⟩ / φ(q) ≤ ‖p‖ / c`; the supremum is a
maximum by homogeneity and compactness of `{φ = 1}`. -/
noncomputable def dualNorm (p : Plane) : ℝ :=
  sSup ((fun q : Plane => ⟪p, q⟫_ℝ / φ q) '' {q | q ≠ 0})

/-- The set `𝒩*` of corner points of `{φ* = 1}`:
`𝒩* = {p ∈ {φ* = 1} | #∂φ*(p) > 1}` (eq. `eq:normball-corners`).

The cardinality condition `#∂φ*(p) > 1` is written `¬ (∂φ*(p)).Subsingleton`; the literal form
`1 < (∂φ*(p)).encard` is `PlanarNorm.mem_cornerSet_iff_one_lt_encard`. -/
def cornerSet : Set Plane :=
  {p | φ.dualNorm p = 1 ∧ ¬ (subdiff φ.dualNorm p).Subsingleton}

/-- The facet cone `𝒬_p = {q ∈ ℝ² | ⟨q, p⟩ = φ(q)}`. -/
def facetCone (p : Plane) : Set Plane :=
  {q | ⟪q, p⟫_ℝ = φ q}

/-- `{w, v}` is the basis of eq. `eq:normball-facets` for `p`:
`‖w‖ = ‖v‖ = 1`, `w × v > 0` and `𝒬_p = {c v - d w | c, d ≥ 0}`.

When it exists such a basis is unique (`v` and `-w` span the two extreme rays of `𝒬_p` and the orientation
`w × v > 0` tells them apart); its existence for `p ∈ 𝒩*` is a claim of the paper, not part of
this definition. -/
def IsFlatConeBasis (p w v : Plane) : Prop :=
  ‖w‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < cross w v ∧
    φ.facetCone p = {x | ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ x = c • v - d • w}

/-- The pair `(w_p, v_p)` of eq. `eq:normball-facets`, chosen
among the pairs satisfying `PlanarNorm.IsFlatConeBasis φ p`; it is `(0, 0)` when there is no such pair
(by the paper, this does not happen for `p ∈ 𝒩*`, the only case in which `w_p, v_p` are used). -/
noncomputable def flatBasis (p : Plane) : Plane × Plane :=
  open Classical in
  if h : ∃ wv : Plane × Plane, φ.IsFlatConeBasis p wv.1 wv.2 then h.choose else (0, 0)

/-- The vector `w_p` of eq. `eq:normball-facets`:
`𝒬_p = {c v_p - d w_p | c, d ≥ 0}`, `‖w_p‖ = ‖v_p‖ = 1`, `w_p × v_p > 0`. -/
noncomputable def flatW (p : Plane) : Plane := (φ.flatBasis p).1

/-- The vector `v_p` of eq. `eq:normball-facets`:
`𝒬_p = {c v_p - d w_p | c, d ≥ 0}`, `‖w_p‖ = ‖v_p‖ = 1`, `w_p × v_p > 0`. -/
noncomputable def flatV (p : Plane) : Plane := (φ.flatBasis p).2

/-- The flat cone `Q_p = {a w_p + b v_p | a, b ≥ 0}` (eq. `eq:normball-flat-cones`).
-/
def flatCone (p : Plane) : Set Plane :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • φ.flatW p + b • φ.flatV p}

/-- The set `ℰ` of extreme points of the unit ball `{φ ≤ 1}` (eq. `eq:extreme-points`).
-/
def extremeSet : Set Plane :=
  Set.extremePoints ℝ {x | φ x ≤ 1}

/-- `φ` is polyhedral (Definition 2.1, `def:norms`):
(i) `𝒩*` is finite and (ii) `ℝ² = ⋃_{p ∈ 𝒩*} 𝒬_p`.
The equivalence with "`{φ ≤ 1}` is a polygon" is a claim of the paper, not this definition. -/
def IsPolyhedral : Prop :=
  φ.cornerSet.Finite ∧ ⋃ p ∈ φ.cornerSet, φ.facetCone p = Set.univ

/-- The unit ball `{φ ≤ 1}` is strictly convex in the sense of Definition 2.1 (`def:norms`):
`𝒩* = ∅`.
The equivalent formulation `{φ = 1} = ℰ` given there is a claim, not this definition. -/
def IsStrictlyConvexBall : Prop :=
  φ.cornerSet = ∅

/-- The main assumption (eq. `eq:linear-assumption`): the unit ball
`{φ ≤ 1}` has at least one boundary facet, i.e. the unit sphere `{φ = 1}` contains a nondegenerate segment.
The reformulation `eq:facets_characterize` as `𝒩* ≠ ∅` is a claim, not this definition. -/
def HasBoundaryFacet : Prop :=
  ∃ a b : Plane, a ≠ b ∧ segment ℝ a b ⊆ {x | φ x = 1}

/-- The effective Hamiltonian, `EReal`-valued:
`H̄_φ(ξ) = max {sup_{p ∈ 𝒩*} ⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p|, 0}` (eq. `eq:effective-hamiltonian`).
The supremum over `𝒩* = ∅` is `⊥`, so the value is then `0`.
No division by zero occurs on `𝒩*` once `IsFlatConeBasis` holds there, since `w_p × v_p > 0`. -/
noncomputable def effHamiltonianE (ξ : Plane) : EReal :=
  max (⨆ p ∈ φ.cornerSet,
    ((⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| : ℝ) : EReal)) 0

/-- The effective Hamiltonian `H̄_φ(ξ)` of eq. `eq:effective-hamiltonian`,
as a real number: `(PlanarNorm.effHamiltonianE φ ξ).toReal`.

The junk value `⊤.toReal = 0` is never hit: `H̄_φ(ξ) < ∞` because at most two `p ∈ 𝒩*` give a positive term
(Proposition `prop:noncoercive` (i)). This finiteness, `∀ ξ, φ.effHamiltonianE ξ ≠ ⊤`, is the first
conjunct of `Prop26ContinuityStmt` (Proposition 2.6, in `ParetoPeeling.Statements.Section2`), not of
`Prop24NoncoerciveStmt`. -/
noncomputable def effHamiltonian (ξ : Plane) : ℝ :=
  (φ.effHamiltonianE ξ).toReal

/-! ### Basic API -/

variable {φ}

/-- The literal form `#∂φ*(p) > 1` of the corner condition (eq. `eq:normball-corners`). -/
lemma mem_cornerSet_iff_one_lt_encard {p : Plane} :
    p ∈ φ.cornerSet ↔ φ.dualNorm p = 1 ∧ 1 < (subdiff φ.dualNorm p).encard := by
  rw [Set.one_lt_encard_iff_nontrivial, ← Set.not_subsingleton_iff]
  rfl

lemma mem_facetCone_iff {p q : Plane} : q ∈ φ.facetCone p ↔ ⟪q, p⟫_ℝ = φ q := Iff.rfl

lemma zero_le_effHamiltonianE (ξ : Plane) : 0 ≤ φ.effHamiltonianE ξ :=
  le_max_right _ _

lemma zero_le_effHamiltonian (ξ : Plane) : 0 ≤ φ.effHamiltonian ξ :=
  EReal.toReal_nonneg (zero_le_effHamiltonianE ξ)

lemma effHamiltonianE_eq_zero_of_isStrictlyConvexBall (h : φ.IsStrictlyConvexBall) (ξ : Plane) :
    φ.effHamiltonianE ξ = 0 := by
  have h' : φ.cornerSet = ∅ := h
  simp [effHamiltonianE, h']

/-! ### Comparison with the Euclidean norm

`c ‖x‖ ≤ φ(x) ≤ C ‖x‖` for some `0 < c ≤ C`; in particular the set in the definition of `φ*` is bounded above,
so `PlanarNorm.dualNorm` is the genuine supremum (`PlanarNorm.div_le_dualNorm`). -/

lemma apply_pos {x : Plane} (hx : x ≠ 0) : 0 < φ x :=
  lt_of_le_of_ne (apply_nonneg _ _) fun h => hx (φ.eq_zero_of_map_eq_zero h.symm)

lemma exists_le_mul_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, φ x ≤ C * ‖x‖ := by
  refine ⟨φ (pt 1 0) + φ (pt 0 1), add_nonneg (apply_nonneg _ _) (apply_nonneg _ _), fun x => ?_⟩
  have hx : x = x 0 • pt 1 0 + x 1 • pt 0 1 := by
    ext i; fin_cases i <;> simp [pt]
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  calc φ x = φ (x 0 • pt 1 0 + x 1 • pt 0 1) := congrArg _ hx
    _ ≤ φ (x 0 • pt 1 0) + φ (x 1 • pt 0 1) := map_add_le_add _ _ _
    _ = |x 0| * φ (pt 1 0) + |x 1| * φ (pt 0 1) := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖x‖ * φ (pt 1 0) + ‖x‖ * φ (pt 0 1) :=
      add_le_add (mul_le_mul_of_nonneg_right h0 (apply_nonneg _ _))
        (mul_le_mul_of_nonneg_right h1 (apply_nonneg _ _))
    _ = (φ (pt 1 0) + φ (pt 0 1)) * ‖x‖ := by ring

protected lemma continuous : Continuous φ := by
  obtain ⟨C, hC, h⟩ := φ.exists_le_mul_norm
  refine (LipschitzWith.of_le_add_mul (Real.toNNReal C) fun x y => ?_).continuous
  rw [Real.coe_toNNReal _ hC, dist_eq_norm]
  calc φ x = φ (y + (x - y)) := congrArg _ (by abel)
    _ ≤ φ y + φ (x - y) := map_add_le_add _ _ _
    _ ≤ φ y + C * ‖x - y‖ := add_le_add le_rfl (h _)

lemma exists_pos_mul_norm_le : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ φ x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) φ.continuous.continuousOn
  have hx₀' : ‖x₀‖ = 1 := by simpa using hx₀
  have hne : x₀ ≠ 0 := by rintro rfl; simp at hx₀'
  refine ⟨φ x₀, φ.apply_pos hne, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Plane) 1 := by
    simp [norm_smul, hx]
  have key : φ x₀ ≤ φ (‖x‖⁻¹ • x) := isMinOn_iff.mp hmin _ hy
  rw [map_smul_eq_mul, norm_inv, norm_norm, le_inv_mul_iff₀ hxpos] at key
  linarith [mul_comm (φ x₀) ‖x‖]

lemma bddAbove_dualNorm_image (p : Plane) :
    BddAbove ((fun q : Plane => ⟪p, q⟫_ℝ / φ q) '' {q | q ≠ 0}) := by
  obtain ⟨c, hc, h⟩ := φ.exists_pos_mul_norm_le
  refine ⟨‖p‖ / c, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [div_le_div_iff₀ (φ.apply_pos hq) hc]
  calc ⟪p, q⟫_ℝ * c ≤ ‖p‖ * ‖q‖ * c := mul_le_mul_of_nonneg_right (real_inner_le_norm p q) hc.le
    _ = ‖p‖ * (c * ‖q‖) := by ring
    _ ≤ ‖p‖ * φ q := mul_le_mul_of_nonneg_left (h q) (norm_nonneg p)

lemma div_le_dualNorm (p : Plane) {q : Plane} (hq : q ≠ 0) : ⟪p, q⟫_ℝ / φ q ≤ φ.dualNorm p :=
  le_csSup (φ.bddAbove_dualNorm_image p) ⟨q, hq, rfl⟩

lemma inner_le_dualNorm_mul (p q : Plane) : ⟪p, q⟫_ℝ ≤ φ.dualNorm p * φ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  exact (div_le_iff₀ (φ.apply_pos hq)).mp (φ.div_le_dualNorm p hq)

end PlanarNorm

end ParetoPeeling
