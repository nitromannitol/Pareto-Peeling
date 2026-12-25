import ParetoPeeling.Statements.Section2
import ParetoPeeling.Infra.ParetoHull

/-! # Steps of the proof of Theorem 2.1 (`thm:cone_efficient`, cone characterization of `int(𝒫(A))`)

Theorem 2.1 is cited in the paper (Durier-Michelot 1986,
Remark 2.1 and Theorem 4.1, with Durier 1987, Proposition 2.5). It is proved here from elementary convex
analysis of the norm `φ`, for every compact `A`. The proof goes through the halfplane condition
`MeetsOpenHalfplanes A x`: `A` meets every open halfplane `x + {z | u × z > 0}`, `u ≠ 0`, bounded by a line
through `x` (the halfplane form of condition (ii) `x ∈ int(conv(A))` of Corollary 2.1).

* `Thm21FlatConeNecStep` (`⇒`, the cones `Q_p`): for compact `A` and `x ∈ int(𝒫(A))`,
  `A ∩ (x + int(Q_p)) ≠ ∅` for every `p ∈ 𝒩*`;
* `Thm21HalfplaneNecStep` (`⇒`, the halfplanes): for compact `A` and `x ∈ int(𝒫(A))`, `MeetsOpenHalfplanes A x`
  (in particular `A ∩ (x + int(H_{q^⊥})) ≠ ∅` for every `q ∈ ℰ`);
* `Thm21HalfplaneOfExtremeStep`: the conditions of Theorem 2.1 (cones `Q_p`, `p ∈ 𝒩*`, and halfplanes
  `H_{q^⊥}`, `q ∈ ℰ`) give `MeetsOpenHalfplanes A x` (a point of `{φ = 1}` which is not extreme lies in the
  interior of a facet `∂φ*(p)`, `p ∈ 𝒩*`, and then `int(Q_{-p})` lies in the halfplane);
* `Thm21HalfplaneOfPolyhedralStep`: if `φ` is polyhedral, the cone conditions alone give
  `MeetsOpenHalfplanes A x` (every `u ≠ 0` lies in some `𝒬_p`, `p ∈ 𝒩*`);
* `Thm21SufficiencyStep` (`⇐`): the cone conditions and `MeetsOpenHalfplanes A x` give `x ∈ int(𝒫(A))`, for
  every `A ⊆ ℝ²`.

`thm21_of_steps` assembles Theorem 2.1 (`Thm21DurierStmt`); the steps are proved in
`ParetoPeeling.Proofs.Sec2.Durier`.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- `A` meets every open halfplane `x + {z | u × z > 0}`, `u ≠ 0`, whose boundary line passes through `x`.
For `q ≠ 0`, `{z | q × z > 0} = int(H_{q^⊥})`, so this is the
halfplane condition of Theorem 2.1 for every direction `q ≠ 0`, not only `q ∈ ℰ`. -/
def MeetsOpenHalfplanes (A : Set Plane) (x : Plane) : Prop :=
  ∀ u : Plane, u ≠ 0 → ∃ a ∈ A, 0 < cross u (a - x)

/-- **Step of Theorem 2.1** (`⇒`, the flat cones): for `A ⊆ ℝ²`
compact and `x ∈ int(𝒫(A))`, `A ∩ (x + int(Q_p)) ≠ ∅` for every `p ∈ 𝒩*`. -/
def Thm21FlatConeNecStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), IsCompact A → ∀ x ∈ interior (paretoHull φ A),
    ∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅

/-- **Step of Theorem 2.1** (`⇒`, the halfplanes): for `A ⊆ ℝ²`
compact and `x ∈ int(𝒫(A))`, `A` meets every open halfplane bounded by a line through `x`. -/
def Thm21HalfplaneNecStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), IsCompact A → ∀ x ∈ interior (paretoHull φ A),
    MeetsOpenHalfplanes A x

/-- **Step of Theorem 2.1** (`⇐`): the cone conditions
`A ∩ (x + int(Q_p)) ≠ ∅` (`p ∈ 𝒩*`) and `A ∩ (x + int(H_{q^⊥})) ≠ ∅` (`q ∈ ℰ`) give
`MeetsOpenHalfplanes A x`. -/
def Thm21HalfplaneOfExtremeStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane) (x : Plane),
    (∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅) →
    (∀ q ∈ φ.extremeSet, A ∩ (x +ᵥ interior (halfspace (perp q))) ≠ ∅) →
      MeetsOpenHalfplanes A x

/-- **Step of Theorem 2.1** (polyhedral case, "the halfspace
constraint is unnecessary"): if `φ` is polyhedral, the cone conditions `A ∩ (x + int(Q_p)) ≠ ∅` (`p ∈ 𝒩*`) give
`MeetsOpenHalfplanes A x`. -/
def Thm21HalfplaneOfPolyhedralStep : Prop :=
  ∀ φ : PlanarNorm, φ.IsPolyhedral → ∀ (A : Set Plane) (x : Plane),
    (∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅) → MeetsOpenHalfplanes A x

/-- **Step of Theorem 2.1** (`⇐`): for every `A ⊆ ℝ²`, if
`A ∩ (x + int(Q_p)) ≠ ∅` for every `p ∈ 𝒩*` and `MeetsOpenHalfplanes A x`, then `x ∈ int(𝒫(A))`. -/
def Thm21SufficiencyStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane) (x : Plane),
    (∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅) → MeetsOpenHalfplanes A x →
      x ∈ interior (paretoHull φ A)

/-- `perp q = 0` only for `q = 0` (namespaced: `perp_ne_zero` is also declared in `Steps/Sec7/Prop74`). -/
lemma Durier.perp_ne_zero {q : Plane} (hq : q ≠ 0) : perp q ≠ 0 := by
  intro h
  apply hq
  have h0 : perp q 0 = 0 := by rw [h]; rfl
  have h1 : perp q 1 = 0 := by rw [h]; rfl
  simp only [perp, pt] at h0 h1
  ext i
  fin_cases i
  · simpa using h1
  · simpa using h0

/-- The extreme points `ℰ` of `{φ ≤ 1}` are nonzero (`0` is the midpoint of `u` and `-u`). -/
lemma ne_zero_of_mem_extremeSet {φ : PlanarNorm} {q : Plane} (hq : q ∈ φ.extremeSet) : q ≠ 0 := by
  rintro rfl
  set u : Plane := (φ (pt 1 0))⁻¹ • pt 1 0
  have hu : φ u = 1 := φ.apply_inv_smul_self pt_one_zero_ne_zero
  have hmem : (0 : Plane) ∈ openSegment ℝ u (-u) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_neg, add_neg_cancel]⟩
  have h := (mem_extremePoints.mp hq).2 u (by simp [hu]) (-u) (by simp [map_neg_eq_map, hu]) hmem
  rw [h.1, map_zero] at hu
  exact zero_ne_one hu

/-- For `q ≠ 0`, `z ∈ x + int(H_{q^⊥})` iff `q × (z - x) > 0`. -/
lemma mem_vadd_interior_halfspace_perp_iff {q : Plane} (hq : q ≠ 0) {x z : Plane} :
    z ∈ x +ᵥ interior (halfspace (perp q)) ↔ 0 < cross q (z - x) := by
  rw [mem_vadd_set_iff_sub_mem, interior_halfspace (Durier.perp_ne_zero hq), Set.mem_setOf_eq,
    cross_eq_inner_perp]

/-- `MeetsOpenHalfplanes A x` gives the halfplane conditions of Theorem 2.1. -/
lemma MeetsOpenHalfplanes.inter_ne_empty {A : Set Plane} {x : Plane} (h : MeetsOpenHalfplanes A x)
    {q : Plane} (hq : q ≠ 0) : A ∩ (x +ᵥ interior (halfspace (perp q))) ≠ ∅ := by
  obtain ⟨a, ha, hpos⟩ := h q hq
  exact Set.nonempty_iff_ne_empty.mp ⟨a, ha, (mem_vadd_interior_halfspace_perp_iff hq).mpr hpos⟩

/-- **Theorem 2.1** (`thm:cone_efficient`) from its steps. -/
theorem thm21_of_steps (hQ : Thm21FlatConeNecStep) (hH : Thm21HalfplaneNecStep)
    (hE : Thm21HalfplaneOfExtremeStep) (hP : Thm21HalfplaneOfPolyhedralStep)
    (hS : Thm21SufficiencyStep) : Thm21DurierStmt := by
  intro φ A hA
  refine ⟨fun x => ⟨fun hx => ⟨hQ φ A hA x hx, fun q hq =>
      (hH φ A hA x hx).inter_ne_empty (ne_zero_of_mem_extremeSet hq)⟩,
    fun h => hS φ A x h.1 (hE φ A x h.1 h.2)⟩, fun hpoly x => ⟨hQ φ A hA x,
    fun h => hS φ A x h (hP φ hpoly A x h)⟩⟩

end ParetoPeeling
