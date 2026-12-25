import ParetoPeeling.Steps.Thm81.BoundarySlabGeometry
import ParetoPeeling.Steps.Thm81.OrthantLinear
import ParetoPeeling.Steps.Thm81.ChainHeightUnion

/-! Orthant coordinates adapted to one facet of a signed cone. -/

open Set

namespace ParetoPeeling.HigherDim

/-- An orthant map with a prescribed sign on one non-axis coordinate. -/
noncomputable def facetOrthantMap {d : ℕ} (k j : Fin d) (s b : Bool)
    (x : Space d) : Fin d → ℝ := fun l =>
  signedCoord k s x + if l = k then 0 else if l = j ∧ b = false then -x l else x l

/-- Its value at the selected facet is the facet functional. -/
theorem facetOrthantMap_facet {d : ℕ} (k j : Fin d) (s b : Bool) (hj : j ≠ k)
    (x : Space d) : facetOrthantMap k j s b x j = coneFacet k j s b x := by
  cases b <;> simp [facetOrthantMap, coneFacet, hj]

/-- A signed-cone vector maps to the nonnegative orthant. -/
theorem facetOrthantMap_nonneg {d : ℕ} (k j : Fin d) (s b : Bool)
    {x : Space d} (hx : x ∈ linfCone k s) (l : Fin d) :
    0 ≤ facetOrthantMap k j s b x l := by
  have h : signedCoord k s x = linfNorm x := hx
  have hl := abs_coordinate_le_linfNorm x l
  unfold facetOrthantMap
  rw [h]
  split_ifs <;> linarith [neg_abs_le (x l), le_abs_self (x l), norm_nonneg (WithLp.ofLp x)]

/-- The facet-adapted orthant map is injective. -/
theorem facetOrthantMap_injective {d : ℕ} (k j : Fin d) (s b : Bool) :
    Function.Injective (facetOrthantMap k j s b) := by
  intro x y h
  have hk := congrFun h k
  have hl (l : Fin d) := congrFun h l
  apply PiLp.ext
  intro l
  by_cases hkl : l = k
  · subst l
    simp [facetOrthantMap, signedCoord] at hk
    cases s <;> simp_all
  · have hh := hl l
    simp [facetOrthantMap, signedCoord] at hk
    simp only [facetOrthantMap, if_neg hkl, signedCoord] at hh
    cases s <;> simp_all <;> split_ifs at hh with hflip <;> simp_all

/-- The facet-adapted orthant map as an invertible linear transformation. -/
noncomputable def facetOrthantLinear {d : ℕ} (k j : Fin d) (s b : Bool) :
    Space d →ₗ[ℝ] Space d where
  toFun x := WithLp.toLp 2 (facetOrthantMap k j s b x)
  map_add' x y := by
    apply PiLp.ext
    intro l
    change facetOrthantMap k j s b (x + y) l = _
    simp only [facetOrthantMap, signedCoord, PiLp.add_apply]
    cases s <;> simp <;> split_ifs <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro l
    change facetOrthantMap k j s b (c • x) l = _
    simp only [facetOrthantMap, signedCoord, PiLp.smul_apply, smul_eq_mul]
    cases s <;> simp <;> split_ifs <;> ring

/-- The facet-adapted transformation is invertible. -/
noncomputable def facetOrthantEquiv {d : ℕ} (k j : Fin d) (s b : Bool) :
    Space d ≃ₗ[ℝ] Space d := by
  apply LinearEquiv.ofBijective (facetOrthantLinear k j s b)
  have hinj : Function.Injective (facetOrthantLinear k j s b) := by
    intro x y h
    apply facetOrthantMap_injective k j s b
    funext l
    exact congrArg (fun z : Space d => z l) h
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The adapted coordinates preserve the signed-cone order. -/
theorem facetOrthantMap_monotone {d : ℕ} (k j : Fin d) (s b : Bool)
    {x y : Space d} (hxy : ConeLE (linfCone k s) x y) :
    facetOrthantMap k j s b x ≤ facetOrthantMap k j s b y := by
  intro l
  have h := facetOrthantMap_nonneg k j s b hxy l
  change 0 ≤ (facetOrthantLinear k j s b (y - x)) l at h
  rw [map_sub] at h
  exact sub_nonneg.mp h

/-- The signed-cone chain height is bounded in facet-adapted orthant coordinates. -/
theorem coneLongestChain_le_facetOrthant_chainHeight {d : ℕ} (k j : Fin d) (s b : Bool)
    (A : Set (Space d)) :
    coneLongestChain (linfCone k s) A ≤
      (facetOrthantMap k j s b '' A).chainHeight (· ≤ ·) := by
  rw [coneLongestChain_eq_chainHeight, Set.chainHeight_eq_iSup]
  apply iSup_le
  intro C
  have hc : IsChain (· ≤ ·) (facetOrthantMap k j s b '' C.val) :=
    C.property.2.image_of_map_rel _ _ _ (fun _ _ h => facetOrthantMap_monotone k j s b h)
  have hsub : facetOrthantMap k j s b '' C.val ⊆ facetOrthantMap k j s b '' A :=
    Set.image_mono C.property.1
  rw [← (facetOrthantMap_injective k j s b).encard_image C.val]
  exact Set.encard_le_chainHeight_of_isChain _ _ hsub hc

end ParetoPeeling.HigherDim
