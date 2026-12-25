import ParetoPeeling.Steps.Thm81.ProjectionInjectivity
import ParetoPeeling.Steps.Thm81.OpenLaw
import ParetoPeeling.Steps.Thm81.Superadditive

/-! Expected signed-cone chain lengths and stationarity. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- The signed-cone chain length is almost everywhere measurable on a bounded
measurable region of a homogeneous Poisson cloud. -/
theorem poisson_volume_linf_chain_aemeasurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (B : Set (Space d)) (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B)
    (k : Fin d) (s : Bool) :
    AEMeasurable (fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat) P := by
  apply nat_aemeasurable_of_upper_tail_events
  intro n
  have hstrict : {ω | n ≤ (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat} =ᵐ[P]
      {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ X ω ∩ B) ∧
        ∀ i j, i < j → x j - x i ∈ interior (linfCone k s)} := by
    filter_upwards [poisson_ae_finite_inter hX hB hbounded.measure_lt_top,
      poisson_volume_ae_no_facet_ties hX B hB hbounded k s] with ω hf ht
    exact propext (coneLongestChain_toNat_ge_iff_strict (n := n) k s (X ω ∩ B) hf
      (zero_not_mem_interior_linfCone k s) ht)
  exact (poisson_measurable_strict_cone_chain (n := n) hX B hB hbounded.measure_lt_top _).nullMeasurableSet.congr hstrict.symm

/-- The expected signed-cone chain length depends only on the intensity. -/
theorem poisson_volume_linf_expected_chain_eq {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)}
    (hX : IsPoissonPointProcess P X volume) (hY : IsPoissonPointProcess P' Y volume)
    (B : Set (Space d)) (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B)
    (k : Fin d) (s : Bool) :
    (∫ ω, ((coneLongestChain (linfCone k s) (X ω ∩ B)).toNat : ℝ) ∂P) =
    ∫ ω, ((coneLongestChain (linfCone k s) (Y ω ∩ B)).toNat : ℝ) ∂P' := by
  let f : Ω → ℕ := fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat
  let g : Ω' → ℕ := fun ω => (coneLongestChain (linfCone k s) (Y ω ∩ B)).toNat
  have hf : AEMeasurable f P := poisson_volume_linf_chain_aemeasurable hX B hB hbounded k s
  have hg : AEMeasurable g P' := poisson_volume_linf_chain_aemeasurable hY B hB hbounded k s
  have hlaw : P.map f = P'.map g := poisson_linf_chain_law_eq_of_ae_no_facet_ties
    hX hY B hB hbounded.measure_lt_top k s
    (poisson_volume_ae_no_facet_ties hX B hB hbounded k s)
    (poisson_volume_ae_no_facet_ties hY B hB hbounded k s)
  calc
    _ = ∫ n : ℕ, (n : ℝ) ∂(P.map f) := (integral_map hf Measurable.of_discrete.aestronglyMeasurable).symm
    _ = ∫ n : ℕ, (n : ℝ) ∂(P'.map g) := by rw [hlaw]
    _ = _ := integral_map hg Measurable.of_discrete.aestronglyMeasurable

/-- Expected chain lengths in consecutive cone intervals are superadditive. -/
theorem poisson_volume_linf_expected_chain_superadditive {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (k : Fin d) (s : Bool) (q r : Space d)
    (hq : q ∈ linfCone k s) (hr : r ∈ linfCone k s) :
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) ∂P) +
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) r)).toNat : ℝ) ∂P) ≤
    ∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) (q + r))).toNat : ℝ) ∂P := by
  let K := linfCone k s
  let B := coneInterval K r
  let Y : Ω → Set (Space d) := fun ω => (fun x => q + x) ⁻¹' X ω
  have hY : IsPoissonPointProcess P Y volume := poisson_recenter hX q
  have hB : MeasurableSet B := (isClosed_coneInterval_linf k s r).measurableSet
  have hb : Bornology.IsBounded B := isBounded_coneInterval_linf k s r
  have hleft := poisson_volume_linf_chain_integrable hX (coneInterval K q)
    (isClosed_coneInterval_linf k s q).measurableSet (isBounded_coneInterval_linf k s q) k s
  have hfull := poisson_volume_linf_chain_integrable hX (coneInterval K (q + r))
    (isClosed_coneInterval_linf k s (q + r)).measurableSet
    (isBounded_coneInterval_linf k s (q + r)) k s
  have hshift : Integrable (fun ω => ((coneLongestChain K
      (X ω ∩ {x | x - q ∈ B})).toNat : ℝ)) P := by
    convert poisson_volume_linf_chain_integrable hY B hB hb k s using 1
    ext ω
    exact congrArg (fun n : ℕ∞ => (n.toNat : ℝ))
      (coneLongestChain_translated_interval K (X ω) q r)
  have heq := poisson_volume_linf_expected_chain_eq hX hY B hB hb k s
  have heq' : (∫ ω, ((coneLongestChain K (X ω ∩ B)).toNat : ℝ) ∂P) =
      ∫ ω, ((coneLongestChain K (X ω ∩ {x | x - q ∈ B})).toNat : ℝ) ∂P := by
    rw [heq]
    apply integral_congr_ae
    filter_upwards with ω
    exact (congrArg (fun n : ℕ∞ => (n.toNat : ℝ))
      (coneLongestChain_translated_interval K (X ω) q r)).symm
  rw [heq']
  exact poisson_linf_expected_chain_concatenation hX k s q r hq hr hleft hshift hfull

/-- A linear upper bound on the expected chain length yields the directional
Fekete limit along integer multiples. -/
theorem poisson_volume_linf_expected_chain_directional_limit {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (k : Fin d) (s : Bool) (q : Space d) (hq : q ∈ linfCone k s)
    (hb : BddAbove (Set.range fun n : ℕ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) ((n : ℝ) • q))).toNat : ℝ) ∂P) / n)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) ((n : ℝ) • q))).toNat : ℝ) ∂P) / n)
        atTop (𝓝 L) ∧
      ∀ n : ℕ, n ≠ 0 →
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) ((n : ℝ) • q))).toNat : ℝ) ∂P) / n ≤ L := by
  have hcone (n : ℕ) : (n : ℝ) • q ∈ linfCone k s := by
    induction n with
    | zero => simp [linfCone, linfNorm]
    | succ n ih =>
      have h := linfCone_add_mem k s ih hq
      simpa [Nat.cast_succ, add_smul] using h
  apply superadditive_normalized_tendsto _ ?_ hb
  intro m n
  simpa only [Nat.cast_add, add_smul] using
    poisson_volume_linf_expected_chain_superadditive hX k s ((m : ℝ) • q) ((n : ℝ) • q)
      (hcone m) (hcone n)

end ParetoPeeling.HigherDim
