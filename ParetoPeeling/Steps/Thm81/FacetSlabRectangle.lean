import ParetoPeeling.Steps.Thm81.FacetOrthant
import ParetoPeeling.Steps.Thm81.DominatedRootScaleThreshold

/-! Rectangular bounds in facet-adapted coordinates. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Widths for a box with one thin coordinate. -/
noncomputable def facetSlabWidths {d : ℕ} (j : Fin d) (B r : ℝ) : Space d :=
  WithLp.toLp 2 (fun l => if l = j then 2 * r else 2 * B)

/-- The volume of a facet box is linear in its thin width. -/
theorem facetSlabWidths_prod {d : ℕ} (j : Fin d) (B r : ℝ) :
    (∏ l, facetSlabWidths j B r l) = 2 * r * (2 * B) ^ (d - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun l => facetSlabWidths j B r l) (Finset.mem_univ j)]
  have hp : (∏ l ∈ Finset.univ.erase j, facetSlabWidths j B r l) =
      (2 * B) ^ (d - 1) := by
    calc
      _ = ∏ _l ∈ Finset.univ.erase j, (2 * B) := by
        apply Finset.prod_congr rfl
        intro l hl
        have hne : l ≠ j := (Finset.mem_erase.mp hl).1
        simp [facetSlabWidths, hne]
      _ = _ := by simp
  rw [hp]
  simp [facetSlabWidths]

/-- Slab widths are nonnegative for nonnegative radius and scale. -/
theorem facetSlabWidths_nonneg {d : ℕ} (j : Fin d) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    ∀ l, 0 ≤ facetSlabWidths j B r l := by
  intro l
  simp only [facetSlabWidths, WithLp.ofLp_toLp]
  split_ifs <;> positivity

/-- Every bounded set fits in a uniformly bounded box after an invertible
linear change of variables and a fixed translation. -/
theorem exists_linearImage_difference_coordinate_bound {d : ℕ} (A : Space d ≃ₗ[ℝ] Space d)
    {U : Set (Space d)} (hU : Bornology.IsBounded U) (x : Space d) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ U, ∀ l, |(A (z - x)) l| ≤ B := by
  have hb : Bornology.IsBounded (A '' U) :=
    A.toLinearMap.toContinuousLinearMap.lipschitz.isBounded_image hU
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨max R 1 + ‖A x‖, ?_, ?_⟩
  · have : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  · intro z hz l
    have h1 : ‖A z‖ ≤ R := hR _ ⟨z, hz, rfl⟩
    have h2 := norm_sub_le (A z) (A x)
    have h3 := PiLp.norm_apply_le (A (z - x)) l
    rw [map_sub] at h3
    rw [map_sub]
    simpa only [Real.norm_eq_abs] using h3.trans (h2.trans
      (add_le_add (h1.trans (le_max_left R 1)) (le_refl ‖A x‖)))

/-- A bounded facet slab fits in a rectangle whose selected width is `2r`. -/
theorem facetSlab_image_subset_rectangle {d : ℕ} (k j : Fin d) (s b : Bool)
    (hj : j ≠ k) (x : Space d) {U : Set (Space d)} {B r : ℝ}
    (hB : ∀ z ∈ U, ∀ l, |((facetOrthantEquiv k j s b) (z - x)) l| ≤ B)
    (_hr : 0 ≤ r) :
    let A := facetOrthantEquiv k j s b
    let a : Space d := WithLp.toLp 2 (fun l => A x l + if l = j then -2 * r else -B)
    A '' {z | z ∈ U ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
      coneFacet k j s b (z - x) < 0} ⊆
      {w | ∀ l, w l ∈ Icc (a l) (a l + facetSlabWidths j B r l)} := by
  intro A a w hw l
  obtain ⟨z, ⟨hz, hlo, hhi⟩, rfl⟩ := hw
  have hdiff : A (z - x) = A z - A x := map_sub A z x
  by_cases hl : l = j
  · subst l
    have he : (A (z - x)) j = coneFacet k j s b (z - x) := by
      exact facetOrthantMap_facet k j s b hj _
    have hc := congrArg (fun w : Space d => w j) hdiff
    change A x j + (if j = j then -2 * r else -B) ≤ A z j ∧
      A z j ≤ A x j + (if j = j then -2 * r else -B) + (if j = j then 2 * r else 2 * B)
    simp only [ite_true]
    simp only [PiLp.sub_apply] at hc
    rw [he] at hc
    constructor <;> linarith
  · have hc := congrArg (fun w : Space d => w l) hdiff
    have hbound := hB z hz l
    simp only [PiLp.sub_apply] at hc
    change A x l + (if l = j then -2 * r else -B) ≤ A z l ∧
      A z l ≤ A x l + (if l = j then -2 * r else -B) + (if l = j then 2 * r else 2 * B)
    simp only [if_neg hl]
    have habs := abs_le.mp hbound
    constructor <;> linarith

/-- Each boundary facet has an arbitrarily small almost-sure root-scale
chain bound when the slab is chosen sufficiently thin. -/
theorem poisson_exists_ae_facetSlab_chainHeight_lt {d : ℕ} (hd : 0 < d)
    (k j : Fin d) (s b : Bool) (hj : j ≠ k) (x : Space d)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    {K : ℝ} (hK : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      coneLongestChain (linfCone k s)
        {z | z ∈ X n ω ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
          coneFacet k j s b (z - x) < 0} <
        (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  let A := facetOrthantEquiv k j s b
  obtain ⟨B, hB, hb⟩ := exists_linearImage_difference_coordinate_bound A hbd x
  let D : ℝ := |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹| *
    (2 * (2 * B) ^ (d - 1) * (2 * Real.exp 1 / K) ^ d)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let r : ℝ := Real.exp (-1) / (D + 1)
  have hr : 0 < r := div_pos (Real.exp_pos _) (by linarith)
  let a : Space d := WithLp.toLp 2 (fun l => A x l + if l = j then -2 * r else -B)
  let q : Space d := facetSlabWidths j B r
  have hlarge : (|(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹| * ∏ l, q l) *
      (2 * Real.exp 1 / K) ^ d ≤ Real.exp (-1) := by
    rw [show (∏ l, q l) = 2 * r * (2 * B) ^ (d - 1) from facetSlabWidths_prod j B r]
    have he : r * D ≤ Real.exp (-1) := by
      dsimp [r]
      have heq : Real.exp (-1) / (D + 1) * (D + 1) = Real.exp (-1) := by field_simp
      nlinarith [mul_nonneg (le_of_lt hr) (show 0 ≤ (1 : ℝ) by norm_num)]
    dsimp [D] at he
    nlinarith
  have hchain := poisson_ae_linearImage_rootScale_chainHeight_lt_of_volume hd X U A a q
    (facetSlabWidths_nonneg j hB.le hr.le) hK hlarge
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hX n hn)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hchain, poisson_ae_all_finite_subset hU hbd X hX] with ω hc hf
  filter_upwards [hc, eventually_ge_atTop 1] with n hn hn1
  let S : Set (Space d) := {z | z ∈ X n ω ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
    coneFacet k j s b (z - x) < 0}
  have hs : S ⊆ {z | z ∈ U ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
      coneFacet k j s b (z - x) < 0} := by
    intro z hz
    exact ⟨(hf n hn1).2 hz.1, hz.2⟩
  have himage : A '' S ⊆ A '' X n ω ∩ {w | ∀ l, w l ∈ Icc (a l) (a l + q l)} := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    exact facetSlab_image_subset_rectangle k j s b hj x hb hr.le ⟨z, hs hz, rfl⟩
  have hm := Set.chainHeight_mono (· ≤ ·) _ _ (Set.image_mono (f := WithLp.ofLp) himage)
  have heq : WithLp.ofLp '' (A '' S) = facetOrthantMap k j s b '' S := by
    ext w
    constructor
    · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨A z, ⟨z, hz, rfl⟩, rfl⟩
  rw [heq] at hm
  exact ((coneLongestChain_le_facetOrthant_chainHeight k j s b S).trans hm).trans_lt hn

end ParetoPeeling.HigherDim
