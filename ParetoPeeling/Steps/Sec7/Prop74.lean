import ParetoPeeling.Statements.Section7Cones
import ParetoPeeling.Proofs.Sec2.Duality
import ParetoPeeling.Steps.Sec2.Cor21

/-! # Steps of the proof of Proposition 7.4 (`P: basic generality`)

Division into steps of the printed proof of Proposition 7.4, together with
the frame identities shared by the proofs of Propositions 7.4-7.6 and Lemma 7.8.

Throughout, `q` is a direction, `⟨·, q⟩` and `⟨·, q^⊥⟩` are the coordinates of the frame `{q, q^⊥}` in which the
quadrants `Q_{±,±}(q)` and the double cone `A_ζ(q)` are written (eq. `eq:plus-minus-cones`),
and for `p ∈ 𝒩*` the facet cone is `𝒬_p = cone{v_p, -w_p} = {x | v_p × x ≥ 0, w_p × x ≥ 0}`
(eq. `eq:normball-facets`; `PlanarNorm.facetCone_eq_setOf_cross`). Since
`v × q^⊥ = ⟨v, q⟩` and `v × q = -⟨v, q^⊥⟩`, membership of `±q`, `±q^⊥` in `𝒬_p` (or its interior) is a sign
condition on `⟨v_p, q⟩, ⟨w_p, q⟩, ⟨v_p, q^⊥⟩, ⟨w_p, q^⊥⟩`.

Steps:
* `Prop74SubsingletonStep`: `#N(q) ≤ 1`, since the interiors `int 𝒬_p`, `p ∈ 𝒩*`, are pairwise
  disjoint;
* `Prop74PerpSignStep`: for `q ∈ ℰ̃`, `⟨v_p, q^⊥⟩ ⟨-w_p, q^⊥⟩ ≥ 0` (here `±q ∉ 𝒬_p`);
* `Prop74AxisSignStep`: if `{p, -p} ∩ N(q) = ∅`, then `⟨v_p, q⟩ ⟨-w_p, q⟩ ≥ 0`
  (here `±q^⊥ ∉ int 𝒬_p`);
* `Prop74QuadrantStep`: the two sign conditions put `𝒬_p = cone{v_p, -w_p}` in one quadrant.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-! ### Frame identities -/

/-- `x × q = -⟨x, q^⊥⟩`. -/
lemma cross_eq_neg_inner_perp (x q : Plane) : cross x q = -⟪x, perp q⟫_ℝ := by
  simp only [cross, inner_eq_coord, perp_zero_coord, perp_one_coord]; ring

/-- `⟨x^⊥, y^⊥⟩ = ⟨x, y⟩`. -/
lemma inner_perp_perp (x y : Plane) : ⟪perp x, perp y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord]; ring

/-- `⟨q, q^⊥⟩ = 0`. -/
lemma inner_self_perp (q : Plane) : ⟪q, perp q⟫_ℝ = 0 := by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord]; ring

/-- Parseval's identity in the frame `{q, q^⊥}`: `⟨x, q⟩² + ⟨x, q^⊥⟩² = |x|² |q|²`. -/
lemma inner_sq_add_inner_perp_sq (x q : Plane) :
    ⟪x, q⟫_ℝ ^ 2 + ⟪x, perp q⟫_ℝ ^ 2 = ‖x‖ ^ 2 * ‖q‖ ^ 2 := by
  rw [norm_sq_eq_coord, norm_sq_eq_coord]
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord]; ring

/-- `|x| |q| ≤ |⟨x, q⟩| + |⟨x, q^⊥⟩|`. -/
lemma norm_mul_norm_le_abs_add_abs (x q : Plane) :
    ‖x‖ * ‖q‖ ≤ |⟪x, q⟫_ℝ| + |⟪x, perp q⟫_ℝ| := by
  have h := inner_sq_add_inner_perp_sq x q
  have h1 := sq_abs ⟪x, q⟫_ℝ
  have h2 := sq_abs ⟪x, perp q⟫_ℝ
  have h3 := mul_nonneg (abs_nonneg ⟪x, q⟫_ℝ) (abs_nonneg ⟪x, perp q⟫_ℝ)
  have h4 : 0 ≤ |⟪x, q⟫_ℝ| + |⟪x, perp q⟫_ℝ| := by positivity
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg q)]

/-- `q ≠ 0 → q^⊥ ≠ 0`. -/
lemma perp_ne_zero {q : Plane} (hq : q ≠ 0) : perp q ≠ 0 := by
  intro h
  rw [← norm_eq_zero, norm_perp, norm_eq_zero] at h
  exact hq h

namespace PlanarNorm

variable (φ : PlanarNorm)

/-- `0 ∈ 𝒬_p`. -/
lemma zero_mem_facetCone (p : Plane) : (0 : Plane) ∈ φ.facetCone p := by
  rw [mem_facetCone_iff, inner_zero_left, map_zero]

/-- For `p ∈ 𝒩*`, every `x ∈ 𝒬_p` is `c v_p - d w_p` with `c, d ≥ 0` (eq. `eq:normball-facets`). -/
lemma exists_eq_of_mem_facetCone {p x : Plane} (hp : p ∈ φ.cornerSet) (hx : x ∈ φ.facetCone p) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ x = c • φ.flatV p - d • φ.flatW p := by
  rw [(isFlatConeBasis_flatW_flatV hp).2.2.2] at hx
  exact hx

/-- For `p ∈ 𝒩*`, the open cone `{x | v_p × x > 0, w_p × x > 0}` lies in `int 𝒬_p`. -/
lemma mem_interior_facetCone_of_cross_pos {p x : Plane} (hp : p ∈ φ.cornerSet)
    (hv : 0 < cross (φ.flatV p) x) (hw : 0 < cross (φ.flatW p) x) : x ∈ interior (φ.facetCone p) := by
  have hopen : IsOpen {y : Plane | 0 < cross (φ.flatV p) y ∧ 0 < cross (φ.flatW p) y} :=
    (isOpen_lt continuous_const (continuous_cross_right _)).inter
      (isOpen_lt continuous_const (continuous_cross_right _))
  refine interior_maximal (fun y hy => ?_) hopen ⟨hv, hw⟩
  rw [facetCone_eq_setOf_cross hp]
  exact ⟨hy.1.le, hy.2.le⟩

/-- For `p ∈ 𝒩*`, if `q ∉ 𝒬_p` and `-q ∉ 𝒬_p`, then `⟨v_p, q^⊥⟩` and `⟨w_p, q^⊥⟩` have strictly opposite
signs. -/
lemma inner_perp_signs_of_notMem {p q : Plane} (hp : p ∈ φ.cornerSet) (hq : q ∉ φ.facetCone p)
    (hq' : -q ∉ φ.facetCone p) :
    (0 < ⟪φ.flatV p, perp q⟫_ℝ ∧ ⟪φ.flatW p, perp q⟫_ℝ < 0) ∨
      (⟪φ.flatV p, perp q⟫_ℝ < 0 ∧ 0 < ⟪φ.flatW p, perp q⟫_ℝ) := by
  rw [facetCone_eq_setOf_cross hp] at hq hq'
  simp only [Set.mem_setOf_eq, cross_eq_neg_inner_perp, perp_neg, inner_neg_right, not_and_or, not_le]
    at hq hq'
  rcases hq with h | h <;> rcases hq' with h' | h'
  · linarith
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · linarith

/-- For `q ∈ ℰ̃` and `p ∈ 𝒩*`: `q ∉ 𝒬_p` and `-q ∉ 𝒬_p` (eq. `eq:tilde-E`, applied to `p` and to
`-p ∈ 𝒩*`, using `𝒬_{-p} = -𝒬_p`). -/
lemma notMem_facetCone_of_mem_offFacetExtremeSet {p q : Plane} (hq : q ∈ φ.offFacetExtremeSet)
    (hp : p ∈ φ.cornerSet) : q ∉ φ.facetCone p ∧ -q ∉ φ.facetCone p := by
  have hq2 := hq.2
  simp only [Set.mem_iUnion, not_exists] at hq2
  refine ⟨fun h => hq2 p hp h, fun h => hq2 (-p) (neg_mem_cornerSet_iff.mpr hp) ?_⟩
  rw [facetCone_neg, Set.mem_neg]
  exact h

/-- `ℰ̃` does not contain `0`. -/
lemma ne_zero_of_mem_offFacetExtremeSet {q : Plane} (hq : q ∈ φ.offFacetExtremeSet) : q ≠ 0 := by
  rintro rfl
  exact zero_notMem_extremeSet φ hq.1

end PlanarNorm

/-! ### The steps of Proposition 7.4 -/

/-- **Step of Proposition 7.4**: `N(q)` has at most one element,
since the interiors `int 𝒬_p`, `p ∈ 𝒩*`, are pairwise disjoint. -/
def Prop74SubsingletonStep : Prop :=
  ∀ (φ : PlanarNorm) (q : Plane), (φ.perpCorners q).Subsingleton

/-- **Step of Proposition 7.4**: for `q ∈ ℰ̃` and `p ∈ 𝒩*`,
`⟨v_p, q^⊥⟩` and `⟨-w_p, q^⊥⟩` have the same sign. -/
def Prop74PerpSignStep : Prop :=
  ∀ φ : PlanarNorm, ∀ q ∈ φ.offFacetExtremeSet, ∀ p ∈ φ.cornerSet,
    0 ≤ ⟪φ.flatV p, perp q⟫_ℝ * ⟪-φ.flatW p, perp q⟫_ℝ

/-- **Step of Proposition 7.4**: if `p ∈ 𝒩*` and
`{p, -p} ∩ N(q) = ∅`, i.e. `{q^⊥, -q^⊥} ∩ int 𝒬_p = ∅`, then `⟨v_p, q⟩` and `⟨-w_p, q⟩` have the same sign. -/
def Prop74AxisSignStep : Prop :=
  ∀ (φ : PlanarNorm) (q : Plane), ∀ p ∈ φ.cornerSet, ({p, -p} : Set Plane) ∩ φ.perpCorners q = ∅ →
    0 ≤ ⟪φ.flatV p, q⟫_ℝ * ⟪-φ.flatW p, q⟫_ℝ

/-- **Step of Proposition 7.4**: if `⟨v_p, q⟩, ⟨-w_p, q⟩`
have the same sign and `⟨v_p, q^⊥⟩, ⟨-w_p, q^⊥⟩` have the same sign, then `𝒬_p = cone{v_p, -w_p}` is contained
in one of the quadrants `Q_{±,±}(q)` of the frame `{q, q^⊥}`. -/
def Prop74QuadrantStep : Prop :=
  ∀ (φ : PlanarNorm) (q : Plane), ∀ p ∈ φ.cornerSet,
    0 ≤ ⟪φ.flatV p, q⟫_ℝ * ⟪-φ.flatW p, q⟫_ℝ → 0 ≤ ⟪φ.flatV p, perp q⟫_ℝ * ⟪-φ.flatW p, perp q⟫_ℝ →
      φ.facetCone p ⊆ quadrantPlusPlus q ∨ φ.facetCone p ⊆ quadrantMinusPlus q ∨
        φ.facetCone p ⊆ quadrantPlusMinus q ∨ φ.facetCone p ⊆ quadrantMinusMinus q

/-- Proposition 7.4 from its steps. -/
theorem prop74_of_steps (hS : Prop74SubsingletonStep) (hP : Prop74PerpSignStep) (hA : Prop74AxisSignStep)
    (hQ : Prop74QuadrantStep) : Prop74BasicGeneralityStmt := fun φ =>
  ⟨fun q _ => Set.encard_le_one_iff_subsingleton.mpr (hS φ q),
    fun q hq p hp hN => hQ φ q p hp (hA φ q p hp hN) (hP φ q hq p hp)⟩

end ParetoPeeling
