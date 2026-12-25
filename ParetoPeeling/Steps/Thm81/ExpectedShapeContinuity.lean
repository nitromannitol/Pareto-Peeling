import ParetoPeeling.Steps.Thm81.ExpectedShapeReflection
import ParetoPeeling.Steps.Thm81.ExpectedShapeBoundary
import ParetoPeeling.Steps.Thm81.ExpectedShapeLowerBound

/-! Continuity of the directional shape at signed-cone facets. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- The orthant-volume parameter varies continuously with the endpoint. -/
theorem continuous_linf_orthant_volume {d : ℕ} (k : Fin d) (s : Bool) :
    Continuous (fun q : Space d =>
      |(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
        ∏ j, signedConeOrthantMap k s q j) := by
  apply continuous_const.mul
  apply continuous_finsetProd
  intro j _
  have hc (i : Fin d) : Continuous (fun x : Space d => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  unfold signedConeOrthantMap
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    split_ifs
    · fun_prop
    · fun_prop

/-- If the orthant-volume parameter vanishes at a cone point, the expected
shape tends to zero there relative to the cone. -/
theorem expectedConeShape_tendsto_zero_of_orthant_volume_zero {d : ℕ}
    (k : Fin d) (s : Bool) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X volume) (q : Space d)
    (hzero : |(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
      ∏ j, signedConeOrthantMap k s q j = 0) :
    Tendsto (expectedConeShape k s hX) (𝓝[linfCone k s] q) (𝓝 0) := by
  let A : Space d → ℝ := fun x =>
    |(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
      ∏ j, signedConeOrthantMap k s x j
  have hA : Tendsto A (𝓝[linfCone k s] q) (𝓝 0) := by
    have hc : Tendsto A (𝓝 q) (𝓝 (A q)) :=
      (continuous_linf_orthant_volume k s).continuousAt
    rw [show A q = 0 from hzero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact lt_of_lt_of_le ha (expectedConeShape_nonneg k s hX x hx)
  · intro ε hε
    let b : ℝ := ε / (4 * Real.exp 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hpow : 0 < b ^ d := pow_pos hb _
    have hε' : 2 * Real.exp 1 * b < ε := by
      dsimp [b]
      have he := Real.exp_pos 1
      field_simp
      nlinarith
    have hsmall : ∀ᶠ x in 𝓝[linfCone k s] q, A x < b ^ d :=
      hA.eventually (Iio_mem_nhds hpow)
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hx hs
    exact lt_of_le_of_lt (expectedConeShape_le_of_orthant_volume_le_pow k s hX x hx b hb.le hs.le) hε'

/-- The reflected orthant-volume bound also forces the shape to vanish continuously. -/
theorem expectedConeShape_tendsto_zero_of_reflected_volume_zero {d : ℕ}
    (k : Fin d) (s : Bool) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X volume) (q : Space d)
    (hzero : |(LinearMap.det (signedConeOrthantEquiv k (!s) : Space d →ₗ[ℝ] Space d))⁻¹| *
      ∏ j, signedConeOrthantMap k (!s) (-q) j = 0) :
    Tendsto (expectedConeShape k s hX) (𝓝[linfCone k s] q) (𝓝 0) := by
  have hneg : Tendsto (fun x : Space d => -x) (𝓝[linfCone k s] q)
      (𝓝[linfCone k (!s)] (-q)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (neg_mem_linfCone_iff k s x).2 hx
  have h := (expectedConeShape_tendsto_zero_of_orthant_volume_zero k (!s) hX (-q) hzero).comp hneg
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact expectedConeShape_reflect k s hX x hx

/-- Every point of a signed-cone boundary nullifies one of the two reflected
orthant-volume parameters. -/
theorem linfCone_boundary_orthant_volume_zero {d : ℕ} (k : Fin d) (s : Bool)
    (q : Space d) (hq : q ∈ linfCone k s) (hboundary : q ∉ interior (linfCone k s)) :
    (|(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
      ∏ j, signedConeOrthantMap k s q j = 0) ∨
    (|(LinearMap.det (signedConeOrthantEquiv k (!s) : Space d →ₗ[ℝ] Space d))⁻¹| *
      ∏ j, signedConeOrthantMap k (!s) (-q) j = 0) := by
  by_cases hq0 : q = 0
  · left
    subst q
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [signedConeOrthantMap]
  · obtain ⟨j, hj, heq⟩ := linfCone_facet_of_not_mem_interior k s q hq hq0 hboundary
    have hforms : signedConeOrthantMap k s q j = 0 ∨
        signedConeOrthantMap k (!s) (-q) j = 0 := by
      cases s <;> rcases heq with heq | heq <;>
        simp only [signedConeOrthantMap, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hj, PiLp.neg_apply] <;>
        (first | (left; linarith) | (right; linarith))
    rcases hforms with h | h
    · left
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) h)
    · right
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) h)

/-- The expected cone-chain shape is continuous on the entire signed cone. -/
theorem expectedConeShape_continuousOn {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume) :
    ContinuousOn (expectedConeShape k s hX) (linfCone k s) := by
  intro q hq
  by_cases hi : q ∈ interior (linfCone k s)
  · exact ((expectedConeShape_continuousOn_interior k s hX q hi).continuousAt
      (isOpen_interior.mem_nhds hi)).continuousWithinAt
  · have hz := expectedConeShape_eq_zero_of_not_mem_interior k s hX q hq hi
    change Tendsto (expectedConeShape k s hX) (𝓝[linfCone k s] q)
      (𝓝 (expectedConeShape k s hX q))
    rw [hz]
    rcases linfCone_boundary_orthant_volume_zero k s q hq hi with h | h
    · exact expectedConeShape_tendsto_zero_of_orthant_volume_zero k s hX q h
    · exact expectedConeShape_tendsto_zero_of_reflected_volume_zero k s hX q h

/-- A unit-intensity Poisson cloud supplies all normalized signed-cone shapes. -/
theorem hasNormalizedConeShapes_of_poisson_cloud {d : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume) :
    HasNormalizedConeShapes (fun ks => expectedConeShape ks.1 ks.2 hX) := by
  intro ⟨k, s⟩
  refine ⟨expectedConeShape_isConeChainShape k s hX,
    expectedConeShape_continuousOn k s hX, ?_, ?_⟩
  · intro q hq
    exact expectedConeShape_pos_of_mem_interior k s hX q hq
  · intro q hq
    apply expectedConeShape_eq_zero_of_not_mem_interior k s hX q
    · exact (isClosed_linfCone k s).closure_eq ▸ frontier_subset_closure hq
    · exact hq.2

end ParetoPeeling.HigherDim
