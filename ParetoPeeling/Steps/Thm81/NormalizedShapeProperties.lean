import ParetoPeeling.Steps.Thm81.PoissonVolumeExistence
import ParetoPeeling.Steps.Thm81.ExpectedShapeReflection

/-! Structural properties of every normalized signed-cone chain shape. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- The normalization determines the shape throughout the closed cone. -/
theorem normalizedConeShape_eq_expected {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    g (k, s) q = expectedConeShape k s hX q := by
  by_cases hi : q ∈ interior (linfCone k s)
  · exact tendsto_nhds_unique ((hg (k, s)).1 Ω P X hX q hi)
      (expectedConeShape_tendsto k s hX q hq)
  · have hf : q ∈ frontier (linfCone k s) := by
      rw [frontier, (isClosed_linfCone k s).closure_eq]
      exact ⟨hq, hi⟩
    rw [(hg (k, s)).2.2.2 q hf,
      expectedConeShape_eq_zero_of_not_mem_interior k s hX q hq hi]

/-- A normalized cone-chain shape is nonnegatively homogeneous on its cone. -/
theorem normalizedConeShape_smul {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (q : Space d) (hq : q ∈ linfCone k s) {c : ℝ} (hc : 0 ≤ c) :
    g (k, s) (c • q) = c * g (k, s) q := by
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := exists_poisson_volume k
  letI := mΩ
  letI := hP
  rw [normalizedConeShape_eq_expected k s g hg hX _ (linfCone_smul_mem k s hq hc),
    normalizedConeShape_eq_expected k s g hg hX q hq]
  exact expectedConeShape_smul_nonneg k s hX q hq hc

/-- Concatenating chains makes each normalized shape superadditive. -/
theorem normalizedConeShape_add {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (q r : Space d) (hq : q ∈ linfCone k s) (hr : r ∈ linfCone k s) :
    g (k, s) q + g (k, s) r ≤ g (k, s) (q + r) := by
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := exists_poisson_volume k
  letI := mΩ
  letI := hP
  rw [normalizedConeShape_eq_expected k s g hg hX q hq,
    normalizedConeShape_eq_expected k s g hg hX r hr,
    normalizedConeShape_eq_expected k s g hg hX _ (linfCone_add_mem k s hq hr)]
  exact expectedConeShape_add k s hX q r hq hr

/-- Each normalized shape is nonnegative on its cone. -/
theorem normalizedConeShape_nonneg {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (q : Space d) (hq : q ∈ linfCone k s) : 0 ≤ g (k, s) q := by
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := exists_poisson_volume k
  letI := mΩ
  letI := hP
  rw [normalizedConeShape_eq_expected k s g hg hX q hq]
  exact expectedConeShape_nonneg k s hX q hq

/-- Opposite signed cones have reflected normalized chain shapes. -/
theorem normalizedConeShape_reflect {d : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (q : Space d) (hq : q ∈ linfCone k s) :
    g (k, !s) (-q) = g (k, s) q := by
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := exists_poisson_volume k
  letI := mΩ
  letI := hP
  rw [normalizedConeShape_eq_expected k (!s) g hg hX _ ((neg_mem_linfCone_iff k s q).2 hq),
    normalizedConeShape_eq_expected k s g hg hX q hq]
  exact expectedConeShape_reflect k s hX q hq

end ParetoPeeling.HigherDim
