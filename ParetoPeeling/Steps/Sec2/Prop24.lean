import ParetoPeeling.Steps.Sec2.Prop23

/-! # Steps of the proof of Proposition 2.4 (`prop:noncoercive`)

The proof of Proposition 2.4 is split into five steps; the
reduction `prop24_of_steps` combines them with Proposition 2.3 (`Prop23KeyDualityStmt`), the disjointness of the
cones `int 𝒬_p` (`PlanarNorm.disjoint_interior_facetCone`) and `𝒬_{-p} = -𝒬_p`, `-p ∈ 𝒩*`
(eq. `eq:negation-thing`, `PlanarNorm.facetCone_neg`, `PlanarNorm.neg_mem_cornerSet_iff`).

* `Prop24PositiveTermStep`: `⟨ξ, v_p⟩⟨ξ, w_p⟩ > 0` implies `ξ ∈ int(Q_p^*) ∪ (-int(Q_p^*))`;
* `Prop24ConeExtremeStep`: `cone(ℰ) ∩ int(𝒬_p) = ∅` for `p ∈ 𝒩*`, since `{φ = 1}` is flat in
  `int(𝒬_p)`;
* `Prop24DecompositionStep` (eq. `eq:decomposition_round_flat`):
  `ℝ² = cone(ℰ) ∪ ⋃_{p ∈ 𝒩*} 𝒬_p`;
* `Prop24FacetBoundaryStep` (not printed): the boundary rays of `𝒬_p` lie in `cone(ℰ)` (the endpoints of the
  facet `∂φ^*(p)` are extreme points of `{φ ≤ 1}`);
* `Prop24InteriorDualStep` (implicit): `η ∈ int(Q_p^*)` implies `⟨η, v_p⟩ < 0` and `⟨η, w_p⟩ < 0`.

**Reported gap.** The printed proof of (ii) ("we conclude by combining this last
observation with (i)") gives only `ξ^⊥ ∈ cone(ℰ) ⇒ H̄_φ(ξ) = 0`. The converse needs
`eq:decomposition_round_flat`, the boundary rays of `𝒬_p` (`Prop24FacetBoundaryStep`, not stated in the paper)
and the converse direction of Proposition 2.3 with `Prop24InteriorDualStep`: if `ξ^⊥ ∉ cone(ℰ)` then
`ξ^⊥ ∈ int(𝒬_p)` for some `p ∈ 𝒩*`, so `-ξ ∈ int(Q_p^*)` and the term of `p` is positive. The statement is
true; the gap is in the exposition only.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

lemma interior_neg_plane (s : Set Plane) : interior (-s) = -interior s :=
  ((Homeomorph.neg Plane).preimage_interior s).symm

/-! ### Steps -/

/-- **Step of Proposition 2.4**: if `⟨ξ, v_p⟩⟨ξ, w_p⟩ > 0`, then
`ξ ∈ int(Q_p^*) ∪ (-int(Q_p^*))`. -/
def Prop24PositiveTermStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ ξ : Plane, 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ →
    ξ ∈ interior (φ.flatDualCone p) ∪ -interior (φ.flatDualCone p)

/-- **Step of Proposition 2.4**: `cone(ℰ) ∩ int(𝒬_p) = ∅` for each `p ∈ 𝒩*`. -/
def Prop24ConeExtremeStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, coneOf φ.extremeSet ∩ interior (φ.facetCone p) = ∅

/-- **Step of Proposition 2.4** (eq. `eq:decomposition_round_flat`):
`ℝ² = cone(ℰ) ∪ ⋃_{p ∈ 𝒩*} 𝒬_p`. -/
def Prop24DecompositionStep : Prop :=
  ∀ φ : PlanarNorm, (Set.univ : Set Plane) = coneOf φ.extremeSet ∪ ⋃ p ∈ φ.cornerSet, φ.facetCone p

/-- **Step of Proposition 2.4** (needed for (ii) "⇒", not stated in the paper): for `p ∈ 𝒩*`, the boundary
`𝒬_p \ int(𝒬_p)` (the two rays spanned by `v_p` and `-w_p`) lies in `cone(ℰ)`. -/
def Prop24FacetBoundaryStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, φ.facetCone p \ interior (φ.facetCone p) ⊆ coneOf φ.extremeSet

/-- **Step of Proposition 2.4** (the interior version): for `p ∈ 𝒩*`,
`η ∈ int(Q_p^*)` implies `⟨η, v_p⟩ < 0` and `⟨η, w_p⟩ < 0`. -/
def Prop24InteriorDualStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ η ∈ interior (φ.flatDualCone p),
    ⟪η, φ.flatV p⟫_ℝ < 0 ∧ ⟪η, φ.flatW p⟫_ℝ < 0

/-! ### Reduction -/

namespace PlanarNorm

variable {φ : PlanarNorm}

/-- `0 < |v_p × w_p|` for `p ∈ 𝒩*`. -/
lemma abs_cross_flatV_flatW_pos {p : Plane} (hp : p ∈ φ.cornerSet) :
    0 < |cross (φ.flatV p) (φ.flatW p)| := by
  rw [abs_cross_flatV_flatW hp]; exact (isFlatConeBasis_flatW_flatV hp).2.2.1

/-- In the printed text: a positive term of `p ∈ 𝒩*` puts `ξ^⊥` in `int(𝒬_q)` for `q = p` or `q = -p` (both in `𝒩*`). -/
lemma exists_perp_mem_interior_facetCone (h23 : Prop23KeyDualityStmt) (hP : Prop24PositiveTermStep)
    {p ξ : Plane} (hp : p ∈ φ.cornerSet)
    (hpos : 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)|) :
    ∃ q ∈ φ.cornerSet, (q = p ∨ q = -p) ∧ perp ξ ∈ interior (φ.facetCone q) := by
  have hprod := (div_pos_iff_of_pos_right (abs_cross_flatV_flatW_pos hp)).1 hpos
  rcases hP φ p hp ξ hprod with h | h
  · have h' : perp (-ξ) ∈ interior (φ.facetCone p) := ((h23 φ p hp (-ξ)).2).1 (by rwa [neg_neg])
    refine ⟨-p, neg_mem_cornerSet_iff.2 hp, Or.inr rfl, ?_⟩
    rw [facetCone_neg, interior_neg_plane, Set.mem_neg, ← perp_neg]
    exact h'
  · exact ⟨p, hp, Or.inl rfl, ((h23 φ p hp ξ).2).1 (Set.mem_neg.1 h)⟩

/-- `H̄_φ(ξ) = 0` iff every term `⟨ξ, v_p⟩⟨ξ, w_p⟩/|v_p × w_p|`, `p ∈ 𝒩*`, is `≤ 0`
(eq. `eq:effective-hamiltonian`). -/
lemma effHamiltonianE_eq_zero_iff (ξ : Plane) : φ.effHamiltonianE ξ = 0 ↔
    ∀ p ∈ φ.cornerSet, ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| ≤ 0 := by
  simp only [effHamiltonianE, max_eq_right_iff, iSup₂_le_iff, EReal.coe_nonpos]

end PlanarNorm

open PlanarNorm in
/-- **Proposition 2.4** from its steps and Proposition 2.3. -/
theorem prop24_of_steps (h23 : Prop23KeyDualityStmt) (hP : Prop24PositiveTermStep)
    (hE : Prop24ConeExtremeStep) (hD : Prop24DecompositionStep) (hB : Prop24FacetBoundaryStep)
    (hI : Prop24InteriorDualStep) : Prop24NoncoerciveStmt := by
  intro φ
  refine ⟨fun ξ => ⟨?_, ?_⟩, fun ξ => ?_⟩
  · -- (i), at most two `p`: the positive `p` are `±p₀` (disjointness of the `int 𝒬_q`)
    set S := {p ∈ φ.cornerSet |
      0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)|}
    rcases S.eq_empty_or_nonempty with hS | ⟨p₀, hp₀, hpos₀⟩
    · simp [hS]
    obtain ⟨q₀, -, hq₀p, hq₀i⟩ := exists_perp_mem_interior_facetCone h23 hP hp₀ hpos₀
    have hsub : S ⊆ {p₀, -p₀} := by
      rintro p ⟨hp, hpos⟩
      obtain ⟨q, -, hqp, hqi⟩ := exists_perp_mem_interior_facetCone h23 hP hp hpos
      have hqq : q = q₀ := by
        by_contra hne
        exact Set.disjoint_left.1 (disjoint_interior_facetCone hne) hqi hq₀i
      subst hqq
      rcases hqp with rfl | rfl <;> rcases hq₀p with h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (by rw [← h, neg_neg]; exact Set.mem_singleton _)
      · exact Or.inl (neg_inj.1 h)
    calc S.encard ≤ ({p₀, -p₀} : Set Plane).encard := Set.encard_le_encard hsub
      _ ≤ ({-p₀} : Set Plane).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton, one_add_one_eq_two]
  · -- (i), position of `ξ^⊥`
    intro p hp hpos
    obtain ⟨q, -, hqp, hqi⟩ := exists_perp_mem_interior_facetCone h23 hP hp hpos
    rcases hqp with rfl | rfl
    · exact Or.inl hqi
    · rw [facetCone_neg, interior_neg_plane] at hqi
      exact Or.inr hqi
  · -- (ii)
    rw [effHamiltonianE_eq_zero_iff]
    constructor
    · intro h0
      have hx : perp ξ ∈ coneOf φ.extremeSet ∪ ⋃ p ∈ φ.cornerSet, φ.facetCone p := hD φ ▸ Set.mem_univ _
      rcases hx with hx | hx
      · exact hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hx
      by_cases hxi : perp ξ ∈ interior (φ.facetCone p)
      · -- `-ξ ∈ int(Q_p^*)`, so the term of `p` is positive
        obtain ⟨hv, hw⟩ := hI φ p hp (-ξ) (((h23 φ p hp ξ).2).2 hxi)
        rw [inner_neg_left, neg_lt_zero] at hv hw
        exact absurd (h0 p hp) (not_le.2 (div_pos (mul_pos hv hw) (abs_cross_flatV_flatW_pos hp)))
      · exact hB φ p hp ⟨hxp, hxi⟩
    · intro hx p hp
      by_contra hpos
      obtain ⟨q, hq, -, hqi⟩ := exists_perp_mem_interior_facetCone h23 hP hp (not_le.1 hpos)
      exact (Set.eq_empty_iff_forall_notMem.1 (hE φ q hq)) _ ⟨hx, hqi⟩

end ParetoPeeling
