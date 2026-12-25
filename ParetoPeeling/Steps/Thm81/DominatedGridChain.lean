import ParetoPeeling.Steps.Thm81.HomogeneousGrid
import ParetoPeeling.Steps.Thm81.PoissonMapping
import ParetoPeeling.Steps.Thm81.RectangleNormalization

/-! Factorial chain bounds under a dominated Poisson intensity. -/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- The uniform-grid bound holds when every cell has at most the stated
intensity, with no assumption of equal cell intensities. -/
theorem poisson_unitGrid_chain_le_of_cell_bound {d r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hfin : ∀ a : Fin d → Fin (n + 1), μ (unitGridCell a) < ∞)
    (hmass : ∀ a : Fin d → Fin (n + 1), (μ (unitGridCell a)).toReal ≤ c) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ((Nat.multichoose (n + 1) r) ^ d : ℕ) * c ^ r + ((n + 1) ^ d : ℕ) * c ^ 2 := by
  have h := poisson_real_ordered_chain_grid_le (r := r) hX (unitGridCube d)
    (unitGridCell (d := d) (n := n)) (unitGridLabel n)
    measurableSet_unitGridCell hfin pairwise_disjoint_unitGridCell
    (fun _ hx => mem_unitGridCell_label n hx)
    (fun x _ y _ hxy => unitGridLabel_mono n x y hxy) c hc hmass
  have hs : (∑ a : Fin d → Fin (n + 1), (μ (unitGridCell a)).toReal ^ 2) ≤
      ∑ _a : Fin d → Fin (n + 1), c ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hmass a) 2
  apply h.trans
  simpa only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, add_comm] using add_le_add_left hs (((Nat.multichoose (n + 1) r) ^ d : ℕ) * c ^ r)

/-- A Poisson cloud with intensity dominated by a constant multiple of
Lebesgue measure satisfies the homogeneous unit-grid chain estimate. -/
theorem poisson_dominated_unitGrid_chain_le {d r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ)
    (hμ : μ ≤ ENNReal.ofReal ρ • volume) (n : ℕ) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ((Nat.multichoose (n + 1) r) ^ d : ℕ) *
        (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ r +
      ((n + 1) ^ d : ℕ) * (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ 2 := by
  have hfin : ∀ a : Fin d → Fin (n + 1),
      (ENNReal.ofReal ρ • (volume : Measure (Space d))) (unitGridCell a) < ∞ := by
    intro a
    rw [Measure.smul_apply, volume_unitGridCell]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  apply poisson_unitGrid_chain_le_of_cell_bound hX n _ (by positivity)
    (fun a => (hμ _).trans_lt (hfin a))
  intro a
  rw [← homogeneous_unitGridCell_mass a ρ hρ]
  exact ENNReal.toReal_mono (ne_of_lt (hfin a)) (hμ _)

/-- A dominated-intensity grid bound in normalized factorial form. -/
theorem poisson_dominated_unitGrid_normalized_le {d r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ) (hμ : μ ≤ ENNReal.ofReal ρ • volume) (n : ℕ) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ρ ^ r * (((1 + (r : ℝ) / (n + 1)) ^ r) / (r.factorial : ℝ)) ^ d +
      ρ ^ 2 * ((n + 1 : ℝ)⁻¹) ^ d := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hb := multichoose_div_pow_le (n + 1) r (by omega)
  push_cast at hb
  have hb' : 0 ≤ (Nat.multichoose (n + 1) r : ℝ) / (n + 1 : ℝ) ^ r :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hn.le _)
  have hp := pow_le_pow_left₀ hb' hb d
  have hmain : ((Nat.multichoose (n + 1) r) ^ d : ℕ) *
      (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ r =
      ρ ^ r * ((Nat.multichoose (n + 1) r : ℝ) / (n + 1 : ℝ) ^ r) ^ d := by
    push_cast
    simp only [div_eq_mul_inv, mul_pow, inv_pow, ← pow_mul]
    rw [Nat.mul_comm d r]
    ring
  have herr : ((n + 1) ^ d : ℕ) * (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ 2 =
      ρ ^ 2 * ((n + 1 : ℝ)⁻¹) ^ d := by
    push_cast
    field_simp
    have hh : (1 + (n : ℝ))⁻¹ ^ d * (1 + (n : ℝ)) ^ d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by positivity)]
      simp
    linear_combination ρ ^ 2 * hh
  calc
    _ ≤ ((Nat.multichoose (n + 1) r) ^ d : ℕ) *
        (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ r +
        ((n + 1) ^ d : ℕ) * (ρ * ((n + 1 : ℝ)⁻¹) ^ d) ^ 2 :=
      poisson_dominated_unitGrid_chain_le ρ hρ hX hμ n
    _ ≤ _ := by
      rw [hmain, herr]
      gcongr

/-- The mesh limit gives the factorial upper tail for dominated-intensity ordered Poisson chains
in the unit cube, in positive dimension. -/
theorem poisson_dominated_unitCube_chain_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ) (hμ : μ ≤ ENNReal.ofReal ρ • volume) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ρ ^ r / (r.factorial : ℝ) ^ d := by
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hq : Tendsto (fun n : ℕ => 1 + (r : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hi)
  have hlim : Tendsto (fun n : ℕ =>
      ρ ^ r * (((1 + (r : ℝ) / (n + 1)) ^ r) / (r.factorial : ℝ)) ^ d +
        ρ ^ 2 * ((n + 1 : ℝ)⁻¹) ^ d) atTop
      (𝓝 (ρ ^ r / (r.factorial : ℝ) ^ d)) := by
    have h := ((tendsto_const_nhds (x := ρ ^ r)).mul (((hq.pow r).div_const (r.factorial : ℝ)).pow d)).add
      ((tendsto_const_nhds (x := ρ ^ 2)).mul (hi.pow d))
    simpa [Nat.ne_of_gt hd, div_eq_mul_inv, inv_pow] using h
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [] with n
  exact poisson_dominated_unitGrid_normalized_le ρ hρ hX hμ n

/-- An invertible linear change of coordinates preserves domination by
homogeneous intensity, with the inverse determinant as the scaling factor. -/
theorem poisson_map_linearEquiv_dominated {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ) (hμ : μ ≤ ENNReal.ofReal ρ • volume)
    (A : Space d ≃ₗ[ℝ] Space d) :
    ∃ ν : Measure (Space d), IsPoissonPointProcess P (fun ω => A '' X ω) ν ∧
      ν ≤ ENNReal.ofReal (ρ * |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|) • volume := by
  let e : Space d ≃ᵐ Space d := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  refine ⟨μ.map e, ?_, ?_⟩
  · simpa only [e, LinearEquiv.coe_toContinuousLinearEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
      ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.toMeasurableEquiv_coe] using
      poisson_map_measurableEquiv hX e
  · have hdet : LinearMap.det (A : Space d →ₗ[ℝ] Space d) ≠ 0 :=
      (LinearEquiv.isUnit_det' A).ne_zero
    have hmap : Measure.map e (ENNReal.ofReal ρ • (volume : Measure (Space d))) =
        ENNReal.ofReal (ρ * |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|) • volume := by
      rw [Measure.map_smul]
      change ENNReal.ofReal ρ • Measure.map (A : Space d →ₗ[ℝ] Space d) volume = _
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, smul_smul,
        ENNReal.ofReal_mul hρ]
    exact (Measure.map_mono hμ e.measurable).trans_eq hmap

/-- An order-preserving linear normalization transfers the unit-cube
factorial bound to any set mapped into the unit cube. -/
theorem poisson_dominated_chain_linear_normalization_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ) (hμ : μ ≤ ENNReal.ofReal ρ • volume)
    (A : Space d ≃ₗ[ℝ] Space d) (B : Set (Space d))
    (hB : ∀ x ∈ B, A x ∈ unitGridCube d)
    (hmono : ∀ x ∈ B, ∀ y ∈ B, (∀ j, x j ≤ y j) → ∀ j, A x j ≤ A y j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ B) ∧ (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      (ρ * |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|) ^ r /
        (r.factorial : ℝ) ^ d := by
  have hsub : {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ B) ∧ (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ⊆
      {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
        (∀ i, x i ∈ (A '' X ω) ∩ unitGridCube d) ∧
        (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} := by
    intro ω ⟨x, hinj, hx, horder⟩
    refine ⟨fun i => A (x i), A.injective.comp hinj, ?_, ?_⟩
    · intro i
      exact ⟨⟨x i, (hx i).1, rfl⟩, hB _ (hx i).2⟩
    · intro i j hij
      exact hmono _ (hx i).2 _ (hx j).2 (horder i j hij)
  obtain ⟨ν, hproc, hν⟩ := poisson_map_linearEquiv_dominated ρ hρ hX hμ A
  exact (measureReal_mono hsub).trans
    (poisson_dominated_unitCube_chain_le hd _ (mul_nonneg hρ (abs_nonneg _)) hproc hν)

/-- A positive rectangle has the same factorial tail bound as the unit cube,
with intensity multiplied by the product of its side lengths. -/
theorem poisson_dominated_rectangle_chain_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ) (hμ : μ ≤ ENNReal.ofReal ρ • volume)
    (q : Fin d → ℝ) (hq : ∀ j, 0 < q j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ orthantRectangle q) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      (ρ * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d := by
  let A := rectangleNormalize q (fun j => ne_of_gt (hq j))
  have hmap : ∀ x ∈ orthantRectangle q, A x ∈ unitGridCube d := by
    intro x hx j
    change 0 ≤ x j / q j ∧ x j / q j < 1
    exact ⟨div_nonneg (hx j).1 (hq j).le, (div_lt_one (hq j)).2 (hx j).2⟩
  have hmono : ∀ x ∈ orthantRectangle q, ∀ y ∈ orthantRectangle q,
      (∀ j, x j ≤ y j) → ∀ j, A x j ≤ A y j := by
    intro x _ y _ hxy j
    change x j / q j ≤ y j / q j
    exact div_le_div_of_nonneg_right (hxy j) (hq j).le
  have hdet : |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹| = ∏ j, q j := by
    rw [show A = rectangleNormalize q (fun j => ne_of_gt (hq j)) from rfl,
      rectangleNormalize_det, Finset.prod_inv_distrib]
    simp only [inv_inv]
    exact abs_of_nonneg (Finset.prod_nonneg fun j _ => (hq j).le)
  simpa only [hdet] using
    poisson_dominated_chain_linear_normalization_le hd ρ hρ hX hμ A (orthantRectangle q) hmap hmono


/-- Coordinatewise chains in a closed nonnegative rectangle obey the same
factorial bound as chains in its interior, including for zero side lengths. -/
theorem poisson_dominated_closed_rectangle_chain_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ) (hμ : μ ≤ ENNReal.ofReal ρ • volume)
    (q : Fin d → ℝ) (hq : ∀ j, 0 ≤ q j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (0 : ℝ) (q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      (ρ * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d := by
  let qn : ℕ → Fin d → ℝ := fun n j => q j + 1 / ((n : ℝ) + 1)
  have hp : ∀ n j, 0 < qn n j := by
    intro n j
    exact add_pos_of_nonneg_of_pos (hq j) (div_pos zero_lt_one (by positivity))
  have ht : ∀ j, Tendsto (fun n => qn n j) atTop (𝓝 (q j)) := by
    intro j
    simpa [qn] using (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)))
  have hprod : Tendsto (fun n => ∏ j, qn n j) atTop (𝓝 (∏ j, q j)) :=
    tendsto_finsetProd _ (fun j _ => ht j)
  have hlim : Tendsto (fun n => (ρ * ∏ j, qn n j) ^ r / (r.factorial : ℝ) ^ d)
      atTop (𝓝 ((ρ * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d)) :=
    ((tendsto_const_nhds.mul hprod).pow r).div_const _
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [] with n
  have hsub : {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (0 : ℝ) (q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ⊆
      {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ orthantRectangle (qn n)) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} := by
    intro ω ⟨x, hi, hm, ho⟩
    refine ⟨x, hi, ?_, ho⟩
    intro i
    refine ⟨(hm i).1, ?_⟩
    intro j
    exact ⟨(hm i).2 j |>.1, lt_of_le_of_lt ((hm i).2 j |>.2)
      (lt_add_of_pos_right _ (div_pos zero_lt_one (by positivity)))⟩
  exact (measureReal_mono hsub).trans
    (poisson_dominated_rectangle_chain_le hd ρ hρ hX hμ (qn n) (hp n))

/-- The intensity of a bounded-domain sample is dominated by constant
intensity on the full space. -/
theorem poissonIntensity_le_homogeneous {d : ℕ} (U : Set (Space d)) (n : ℕ) :
    poissonIntensity U n ≤ ENNReal.ofReal (n : ℝ) • volume := by
  rw [poissonIntensity, MeasureTheory.withDensity_const]
  intro B
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

/-- Restricted unit-density samples obey the closed-rectangle factorial
chain bound at every index. -/
theorem poisson_restricted_closed_rectangle_chain_le {d r n : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {U : Set (Space d)}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (q : Fin d → ℝ) (hq : ∀ j, 0 ≤ q j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (0 : ℝ) (q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ((n : ℝ) * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d :=
  poisson_dominated_closed_rectangle_chain_le hd n (Nat.cast_nonneg n) hX
    (poissonIntensity_le_homogeneous U n) q hq

end ParetoPeeling.HigherDim
