import ParetoPeeling.Steps.Thm81.ExpectedShapeUpperBound
import ParetoPeeling.Steps.Thm81.PoissonMapping

/-! Reflection symmetry of the expected signed-cone shape. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- Negation interchanges the two signed cones along the same axis. -/
theorem neg_mem_linfCone_iff {d : ℕ} (k : Fin d) (s : Bool) (x : Space d) :
    -x ∈ linfCone k (!s) ↔ x ∈ linfCone k s := by
  cases s <;> simp [linfCone, linfNorm, PiLp.neg_apply]

/-- Negation preserves the law of a homogeneous unit-intensity Poisson cloud. -/
theorem poisson_volume_neg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X volume) :
    IsPoissonPointProcess P (fun ω => (fun x : Space d => -x) '' X ω) volume := by
  let e : Space d ≃ᵐ Space d := (Homeomorph.neg (Space d)).toMeasurableEquiv
  have hp := poisson_map_measurableEquiv hX e
  have hm : Measure.map e (volume : Measure (Space d)) = volume := by
    change Measure.map (fun x : Space d => -x) volume = volume
    exact Measure.map_neg_eq_self volume
  rw [hm] at hp
  exact hp

/-- Negation maps an interval to the interval of the opposite signed cone. -/
theorem coneInterval_linf_neg_image {d : ℕ} (k : Fin d) (s : Bool) (q : Space d) :
    (fun x : Space d => -x) '' coneInterval (linfCone k s) q =
      coneInterval (linfCone k (!s)) (-q) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change -y ∈ linfCone k (!s) ∧ -q - -y ∈ linfCone k (!s)
    exact ⟨(neg_mem_linfCone_iff k s y).2 hy.1, by
      rw [show -q - -y = -(q - y) by abel]
      exact (neg_mem_linfCone_iff k s (q - y)).2 hy.2⟩
  · intro hx
    refine ⟨-x, ?_, by simp⟩
    change -x ∈ linfCone k s ∧ q - -x ∈ linfCone k s
    have h1 := (neg_mem_linfCone_iff k (!s) x).2 hx.1
    have h2 := (neg_mem_linfCone_iff k (!s) (-q - x)).2 hx.2
    simp only [Bool.not_not] at h1 h2
    constructor
    · exact h1
    · convert h2 using 1; abel

/-- Negation preserves longest-chain length while reversing the cone sign. -/
theorem coneLongestChain_linf_neg_image {d : ℕ} (k : Fin d) (s : Bool)
    (A : Set (Space d)) :
    coneLongestChain (linfCone k (!s)) ((fun x : Space d => -x) '' A) =
      coneLongestChain (linfCone k s) A := by
  let e : ConeLE (linfCone k s) ↪r ConeLE (linfCone k (!s)) :=
    { toFun := fun x => -x
      inj' := fun _ _ h => neg_injective h
      map_rel_iff' := by
        intro x y
        change -y - -x ∈ linfCone k (!s) ↔ y - x ∈ linfCone k s
        rw [show -y - -x = -(y - x) by abel]
        exact neg_mem_linfCone_iff k s (y - x) }
  simp only [coneLongestChain_eq_chainHeight]
  exact Set.chainHeight_eq_of_relEmbedding A e

/-- Reflection identifies the expected shapes of opposite signed cones. -/
theorem expectedConeShape_reflect {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    expectedConeShape k (!s) hX (-q) = expectedConeShape k s hX q := by
  let Y : Ω → Set (Space d) := fun ω => (fun x : Space d => -x) '' X ω
  have hY : IsPoissonPointProcess P Y volume := poisson_volume_neg hX
  have hnq : -q ∈ linfCone k (!s) := (neg_mem_linfCone_iff k s q).2 hq
  have hl := expectedConeShape_tendsto k (!s) hX (-q) hnq
  have hr := expectedConeShape_tendsto k s hY q hq
  have hchain (t : ℝ) (ω : Ω) :
      coneLongestChain (linfCone k (!s))
        (X ω ∩ coneInterval (linfCone k (!s)) (t • -q)) =
      coneLongestChain (linfCone k s)
        (Y ω ∩ coneInterval (linfCone k s) (t • q)) := by
    have himage : (fun x : Space d => -x) ''
        (Y ω ∩ coneInterval (linfCone k s) (t • q)) =
        X ω ∩ coneInterval (linfCone k (!s)) (t • -q) := by
      rw [Set.image_inter neg_injective]
      have hYneg : (fun x : Space d => -x) '' Y ω = X ω := by
        simp [Y]
      rw [hYneg, coneInterval_linf_neg_image]
      simp
    rw [← himage, coneLongestChain_linf_neg_image]
  have heq : expectedConeShape k (!s) hX (-q) = expectedConeShape k s hY q := by
    apply tendsto_nhds_unique hl
    apply hr.congr'
    filter_upwards with t
    congr 2
    funext ω
    rw [hchain]
  rw [heq]
  apply tendsto_nhds_unique (expectedConeShape_tendsto k s hY q hq)
  apply (expectedConeShape_tendsto k s hX q hq).congr'
  filter_upwards with t
  congr 1
  exact (poisson_volume_linf_expected_chain_eq hY hX _
    (isClosed_coneInterval_linf k s (t • q)).measurableSet
    (isBounded_coneInterval_linf k s (t • q)) k s).symm

end ParetoPeeling.HigherDim
