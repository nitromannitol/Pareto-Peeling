import ParetoPeeling.Steps.Thm81.MovingIntervalLaw
import ParetoPeeling.Steps.Thm81.MovingIntervalIndex
import ParetoPeeling.Steps.Thm81.PoissonChainAEMeasurable
import ParetoPeeling.Steps.Thm81.PoissonMapping
import ParetoPeeling.Steps.Thm81.ChainShapeComplete
import ParetoPeeling.Steps.Thm81.ProjectionInjectivity
import ParetoPeeling.Steps.Thm81.StrictChains
import ParetoPeeling.Steps.Thm81.OpenLaw

/-! # Probability transfer and existence for the moving-interval Borel-Cantelli step -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

/-- The chain length of a Poisson cloud of intensity `poissonIntensity U n` restricted to a
bounded measurable subset of `U` is almost surely measurable. It is integrable, by the
no-facet-tie argument, and an integrable real function of a natural-valued observable makes
the observable almost surely measurable. This route works in every universe of the sample space. -/
theorem coneChain_aemeasurable_of_restrict {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Set (Space d)} {U : Set (Space d)}
    {n : ℕ} (hX : IsPoissonPointProcess P X (poissonIntensity U n)) (k : Fin d) (s : Bool)
    {B : Set (Space d)} (hB : MeasurableSet B) (hbd : Bornology.IsBounded B) (hBU : B ⊆ U) :
    AEMeasurable (fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat) P := by
  have hX' := poisson_process_restrict_domain hX hB hBU
  have hties := ae_no_facet_ties_of_poissonIntensity hX' hB hbd k s
  have hint := poisson_linf_chain_integrable_of_ae_no_facet_ties hX' B hB
    (poissonIntensity_lt_top_of_bounded n hB hbd) k s hties
  have hae : AEMeasurable ((Nat.cast : ℕ → ℝ) ∘ fun ω =>
      (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat) P := by
    have h := hint.aestronglyMeasurable.aemeasurable
    simpa only [Set.inter_assoc, Set.inter_self, Function.comp_def] using h
  exact (MeasurableEmbedding.natCast (α := ℝ)).aemeasurable_comp_iff.1 hae

/-- **Probability transfer.** For a cloud of intensity `n U` and a homogeneous cloud of intensity
`n`, the probabilities of the events `{chain length of · ∩ B ∈ S}` agree when `B ⊆ U`. -/
theorem prob_chain_mem_eq_of_subset {d : ℕ} [NeZero d] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {U : Set (Space d)} {n : ℕ} {X : Ω → Set (Space d)}
    {Y : Ω' → Set (Space d)}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (hY : IsPoissonPointProcess P' Y (poissonIntensity (Set.univ : Set (Space d)) n))
    {B : Set (Space d)} (hB : MeasurableSet B) (hbd : Bornology.IsBounded B) (hBU : B ⊆ U)
    (k : Fin d) (s : Bool) (S : Set ℕ) :
    P {ω | (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat ∈ S} =
      P' {ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ B)).toNat ∈ S} := by
  have hf := coneChain_aemeasurable_of_restrict hX k s hB hbd hBU
  have hg := coneChain_aemeasurable_of_restrict hY k s hB hbd (Set.subset_univ B)
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hlaw := poisson_chain_law_eq_of_subset hX hY hB hbd hBU k s
  change P ((fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat) ⁻¹' S) =
    P' ((fun ω => (coneLongestChain (linfCone k s) (Y ω ∩ B)).toNat) ⁻¹' S)
  rw [← Measure.map_apply_of_aemeasurable hf hS, ← Measure.map_apply_of_aemeasurable hg hS,
    hlaw]

/-- A homogeneous Poisson cloud of intensity `n` (on the whole space) exists on some probability
space, for every `n ≥ 1` in every dimension `d ≥ 1`. -/
theorem exists_poisson_univ_intensity {d : ℕ} (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → Set (Space d)),
      IsPoissonPointProcess P Y (poissonIntensity (Set.univ : Set (Space d)) n) := by
  obtain ⟨Ω, hΩ, P, hP, Zc, hZc⟩ := exists_poisson_volume (⟨0, hd⟩ : Fin d)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let c : ℝ := (n : ℝ) ^ (-(1 / (d : ℝ)))
  have hc : 0 < c := Real.rpow_pos_of_pos hn0 _
  have hcd : c ^ d = (n : ℝ)⁻¹ := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    rw [show (-(1 / (d : ℝ))) * ((d : ℕ) : ℝ) = -1 by field_simp]
    rw [Real.rpow_neg_one]
  let e : Space d ≃ᵐ Space d := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have he : (e : Space d → Space d) = fun x => c • x := rfl
  have hp := poisson_map_measurableEquiv hZc e
  have hmap : Measure.map e (volume : Measure (Space d)) =
      poissonIntensity (Set.univ : Set (Space d)) n := by
    rw [poissonIntensity_univ_eq_smul]
    have h2 : Measure.map e (volume : Measure (Space d)) =
        ENNReal.ofReal |(c ^ Module.finrank ℝ (Space d))⁻¹| • volume := by
      rw [he]
      exact Measure.map_addHaar_smul volume hc.ne'
    rw [h2, finrank_euclideanSpace_fin, hcd, inv_inv, abs_of_nonneg hn0.le]
  rw [hmap] at hp
  refine ⟨Ω, hΩ, P, hP, fun ω => (fun x : Space d => c • x) '' Zc ω, ?_⟩
  rw [← he]
  exact hp

/-- **Borel-Cantelli for one data interval (L3).** If the translate `a + [0,q]_K` lies in `U`,
then almost surely, eventually in `n`, the normalized longest chain of `X n` in that translate is
within `ε` of `g_K(q)`. The clouds `X n` are only required to be Poisson of intensity `n U`. -/
theorem moving_data_ae_eventually {d : ℕ} [NeZero d] (hTal : TalagrandProductConcentrationInput)
    (k : Fin d) (s : Bool) (g : Space d → ℝ) (hg : IsConeChainShape (linfCone k s) g)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) (hgq : 0 < g q)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set (Space d)) (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    (a : Space d) (hBU : (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ (-(1 / (d : ℝ))) * ((coneLongestChain (linfCone k s)
        (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q| ≤ ε := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hαpos : 0 < 1 / (d : ℝ) := div_pos one_pos hd
  have hB : MeasurableSet ((fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q) :=
    (isClosed_coneInterval_linf k s q).measurableSet.preimage (measurable_id.sub_const a)
  have hbd : Bornology.IsBounded ((fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q) := by
    obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 (isBounded_coneInterval_linf k s q)
    refine isBounded_iff_forall_norm_le.2 ⟨C₀ + ‖a‖, fun z hz => ?_⟩
    have h1 := hC₀ (z - a) hz
    calc ‖z‖ = ‖(z - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ C₀ + ‖a‖ := by linarith
  -- one threshold `1/(m+1)` at a time
  have hmain : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ¬ (1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone k s)
          (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
          g q|) := by
    intro m
    have hδpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨T₀, hT₀, hbound⟩ :=
      chain_index_bound_uniform hTal k s g hg q hq hgq (1 / ((m : ℝ) + 1)) hδpos
    have hcpos : 0 < (1 / ((m : ℝ) + 1)) ^ 2 / (16 * (2 * (g q + 1 / ((m : ℝ) + 1)) +
        1 / ((m : ℝ) + 1))) := by
      apply div_pos (by positivity)
      have : 0 < g q + 1 / ((m : ℝ) + 1) := by linarith
      linarith
    -- per-index probability bound, through the law identity and the homogeneous bound
    have hper : ∀ n : ℕ, 1 ≤ n → T₀ ≤ (n : ℝ) ^ (1 / (d : ℝ)) →
        P.real {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
            g q|} ≤
          4 * Real.exp (-((1 / ((m : ℝ) + 1)) ^ 2 / (16 * (2 * (g q + 1 / ((m : ℝ) + 1)) +
            1 / ((m : ℝ) + 1))) * (n : ℝ) ^ (1 / (d : ℝ)))) := by
      intro n hn hT
      obtain ⟨Ω', hΩ', P', hP', Y, hY⟩ :=
        exists_poisson_univ_intensity (d := d) (Nat.pos_of_ne_zero (NeZero.ne d)) n hn
      have h1 := prob_chain_mem_eq_of_subset (hX n hn) hY hB hbd hBU k s
        {v : ℕ | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) * (v : ℝ) - g q|}
      have h2 := hbound n hn hT a Ω' P' Y hY
      have h1r : P.real {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
            g q|} = P'.real {ω' | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            (Y ω' ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
            g q|} := by
        simp only [measureReal_def]
        exact congrArg ENNReal.toReal h1
      rw [h1r]
      exact h2
    -- summability of the per-index probabilities, then Borel-Cantelli
    have hsumm : Summable (fun n : ℕ => P.real {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^
        (-(1 / (d : ℝ))) * ((coneLongestChain (linfCone k s)
          (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
          g q|}) := by
      refine Summable.of_norm_bounded_eventually_nat
        (summable_exp_neg_mul_nat_rpow hcpos hαpos |>.mul_left 4) ?_
      have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ T₀ ≤ (n : ℝ) ^ (1 / (d : ℝ)) :=
        (eventually_ge_atTop 1).and
          (((tendsto_rpow_atTop hαpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T₀)
      filter_upwards [hev] with n hn
      rw [Real.norm_of_nonneg measureReal_nonneg, neg_mul]
      exact hper n hn.1 hn.2
    have hfin : ∑' n : ℕ, P {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
            g q|} ≠ ⊤ := by
      have hcongr : ∀ n : ℕ, P {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s)
            (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
            g q|} = ENNReal.ofReal (P.real {ω | 1 / ((m : ℝ) + 1) < |(n : ℝ) ^
              (-(1 / (d : ℝ))) * ((coneLongestChain (linfCone k s)
                (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat :
                ℝ) - g q|}) := fun n => (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      rw [tsum_congr hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hsumm]
      exact ENNReal.ofReal_ne_top
    exact MeasureTheory.ae_eventually_notMem hfin
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ¬ (1 / ((m : ℝ) + 1) < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone k s)
          (X n ω ∩ (fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
          g q|) :=
    ae_all_iff.2 hmain
  filter_upwards [hall] with ω hω
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m] with n hn
  exact (not_lt.1 hn).trans hm.le

end ParetoPeeling.HigherDim
