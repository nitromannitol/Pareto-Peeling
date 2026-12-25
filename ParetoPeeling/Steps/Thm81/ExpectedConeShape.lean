import ParetoPeeling.Steps.Thm81.ExpectedLinearBound
import Mathlib.Analysis.Convex.Continuous

/-! Directional expected shape of signed-cone chains. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- The directional expected-chain limit associated with a homogeneous cloud. -/
noncomputable def expectedConeShape {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume) (q : Space d) : ℝ := by
  classical
  exact if hq : q ∈ linfCone k s then
    Classical.choose (poisson_volume_linf_expected_chain_real_limit_unconditional k s hX q hq)
  else 0

/-- The expected-chain limit exists at every point of the signed cone. -/
theorem expectedConeShape_tendsto {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) / t)
      atTop (𝓝 (expectedConeShape k s hX q)) := by
  unfold expectedConeShape
  rw [dif_pos hq]
  exact Classical.choose_spec (poisson_volume_linf_expected_chain_real_limit_unconditional k s hX q hq)

/-- The directional limit is independent of the realization of the Poisson cloud. -/
theorem expectedConeShape_isConeChainShape {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume) :
    IsConeChainShape (linfCone k s) (expectedConeShape k s hX) := by
  intro Ω' _ P' _ Y hY q hq
  have hl := expectedConeShape_tendsto k s hX q (interior_subset hq)
  apply hl.congr'
  filter_upwards with t
  congr 1
  exact (poisson_volume_linf_expected_chain_eq hX hY _
    (isClosed_coneInterval_linf k s (t • q)).measurableSet
    (isBounded_coneInterval_linf k s (t • q)) k s)

/-- The directional expected shape is positively homogeneous on the cone. -/
theorem expectedConeShape_smul {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) {c : ℝ} (hc : 0 < c) :
    expectedConeShape k s hX (c • q) = c * expectedConeShape k s hX q := by
  apply tendsto_nhds_unique (expectedConeShape_tendsto k s hX (c • q)
    (linfCone_smul_mem k s hq hc.le))
  exact poisson_volume_linf_expected_chain_limit_smul k s q c _ hc
    (expectedConeShape_tendsto k s hX q hq)

/-- Concatenation makes the expected shape superadditive on the cone. -/
theorem expectedConeShape_add {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q r : Space d) (hq : q ∈ linfCone k s) (hr : r ∈ linfCone k s) :
    expectedConeShape k s hX q + expectedConeShape k s hX r ≤
      expectedConeShape k s hX (q + r) :=
  poisson_volume_linf_expected_chain_limit_add hX k s q r hq hr _ _ _
    (expectedConeShape_tendsto k s hX q hq) (expectedConeShape_tendsto k s hX r hr)
    (expectedConeShape_tendsto k s hX (q + r) (linfCone_add_mem k s hq hr))

/-- Each signed cone is convex. -/
theorem convex_linfCone {d : ℕ} (k : Fin d) (s : Bool) : Convex ℝ (linfCone k s) := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy a b ha hb _
  exact linfCone_add_mem k s (linfCone_smul_mem k s hx ha) (linfCone_smul_mem k s hy hb)

/-- The directional expected shape vanishes at the cone vertex. -/
theorem expectedConeShape_zero {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume) :
    expectedConeShape k s hX 0 = 0 := by
  have hz : (0 : Space d) ∈ linfCone k s := by cases s <;> simp [linfCone, linfNorm]
  have h := expectedConeShape_smul k s hX 0 hz (c := 2) (by norm_num)
  simp only [smul_zero] at h
  linarith

/-- Nonnegative homogeneity of the directional expected shape. -/
theorem expectedConeShape_smul_nonneg {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) {c : ℝ} (hc : 0 ≤ c) :
    expectedConeShape k s hX (c • q) = c * expectedConeShape k s hX q := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [expectedConeShape_zero]
  · exact expectedConeShape_smul k s hX q hq hc

/-- The directional expected shape is concave on the signed cone. -/
theorem expectedConeShape_concave {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume) :
    ConcaveOn ℝ (linfCone k s) (expectedConeShape k s hX) := by
  refine ⟨convex_linfCone k s, ?_⟩
  intro x hx y hy a b ha hb _
  have h := expectedConeShape_add k s hX (a • x) (b • y)
    (linfCone_smul_mem k s hx ha) (linfCone_smul_mem k s hy hb)
  rw [expectedConeShape_smul_nonneg k s hX x hx ha,
    expectedConeShape_smul_nonneg k s hX y hy hb] at h
  simpa [smul_eq_mul] using h

/-- The directional expected shape is continuous in the cone interior. -/
theorem expectedConeShape_continuousOn_interior {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume) :
    ContinuousOn (expectedConeShape k s hX) (interior (linfCone k s)) :=
  (expectedConeShape_concave k s hX).continuousOn_interior

end ParetoPeeling.HigherDim
