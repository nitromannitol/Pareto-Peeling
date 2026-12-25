import ParetoPeeling.Proofs.Thm81.ConeGapFinite
import ParetoPeeling.Proofs.Thm81.ConeGapCover
import ParetoPeeling.Steps.Thm81.MovingIntervalBC
import ParetoPeeling.Steps.Thm81.ChainShapeComplete
import ParetoPeeling.Steps.Thm81.ChainShapeAE
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure
import ParetoPeeling.Steps.Thm81.PoissonVolumeExistence
import ParetoPeeling.Steps.Thm81.PoissonMapping

/-! # Theorem 8.1: the uncontained-base upper chain bound

For a Poisson family `X n` of intensity `n U` and any base
point `a` (no containment of the translate of the cone interval in `U`), almost surely and eventually
in `n`, `n^{-1/d} ℓ_K (X n ∩ (a + [0,q]_K)) ≤ g_K(q) + ε`.

Proof: the points of `X n` lie in `U` almost surely (`coneGap_ae_finite_inside`), so the chain count in
`a + [0,q]_K` equals the one in `(a + [0,q]_K) ∩ U`. The law of that count is the law of the count for a
homogeneous cloud of intensity `n` (`prob_chain_mem_eq_of_subset`), and the homogeneous upper tail is
summable (`chain_shape_complete`, after translation by `a`). Borel-Cantelli finishes.
The Talagrand input `TalagrandProductConcentrationInput` is an explicit hypothesis. -/

open MeasureTheory ProbabilityTheory Filter Set

universe v

namespace ParetoPeeling.HigherDim

/-- **Named input (G): uncontained-base upper chain bound.** For every base point `a`, almost surely and
eventually in `n`, the normalized longest chain of `X n` in the translate `a + [0,q]_K` of the cone
interval is at most `g_K(q) + ε`. No containment of the translate in `U` is assumed. -/
def Thm81UncontainedBaseUpperChain : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ ks : Fin d × Bool, ∀ q ∈ interior (linfCone ks.1 ks.2), ∀ a : Space d,
        ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          (n : ℝ) ^ (-(1 / (d : ℝ))) *
            ((coneLongestChain (linfCone ks.1 ks.2)
              (X n ω ∩ {w | w - a ∈ coneInterval (linfCone ks.1 ks.2) q})).toNat : ℝ) ≤
              g ks q + ε

/-- The translated cone interval `{w | w - a ∈ [0,q]_K}`. -/
def transInterval {d : ℕ} (K : Set (Space d)) (q a : Space d) : Set (Space d) :=
  (fun z : Space d => z - a) ⁻¹' coneInterval K q

/-- The count threshold of the upper bound: `m ∈ upperCount g0 ε d n` iff `g0 + ε < n^{-1/d} m`. -/
def upperCount (g0 ε : ℝ) (d n : ℕ) : Set ℕ :=
  {m : ℕ | g0 + ε < (n : ℝ) ^ (-(1 / (d : ℝ))) * (m : ℝ)}

theorem upperCount_upward (g0 ε : ℝ) (d n : ℕ) :
    ∀ m m' : ℕ, m ≤ m' → m ∈ upperCount g0 ε d n → m' ∈ upperCount g0 ε d n := by
  intro m m' hmm hm
  simp only [upperCount, Set.mem_setOf_eq] at hm ⊢
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hmm' : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hmm
  exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left hmm' hc)

theorem measurableSet_transInterval {d : ℕ} (k : Fin d) (s : Bool) (q a : Space d) :
    MeasurableSet (transInterval (linfCone k s) q a) :=
  (isClosed_coneInterval_linf k s q).measurableSet.preimage (continuous_sub_right a).measurable

theorem isBounded_transInterval {d : ℕ} (k : Fin d) (s : Bool) (q a : Space d) :
    Bornology.IsBounded (transInterval (linfCone k s) q a) := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 (isBounded_coneInterval_linf k s q)
  refine isBounded_iff_forall_norm_le.2 ⟨C₀ + ‖a‖, fun z hz => ?_⟩
  have h1 : ‖z - a‖ ≤ C₀ := hC₀ (z - a) hz
  calc ‖z‖ = ‖(z - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ C₀ + ‖a‖ := by linarith

/-- A homogeneous Poisson family of intensities `n` (on the whole space) for all `n ≥ 1`, on one
probability space: the scalings `n^{-1/d} •` of one unit-intensity cloud. -/
theorem exists_poisson_univ_family {d : ℕ} (hd : 0 < d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → Set (Space d)), ∀ n : ℕ, 1 ≤ n →
        IsPoissonPointProcess P (Y n) (poissonIntensity (Set.univ : Set (Space d)) n) := by
  obtain ⟨Ω, hΩ, P, hP, Zc, hZc⟩ := exists_poisson_volume (⟨0, hd⟩ : Fin d)
  refine ⟨Ω, hΩ, P, hP, fun n ω => (fun x : Space d => ((n : ℝ) ^ (-(1 / (d : ℝ)))) • x) '' Zc ω,
    fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set c : ℝ := (n : ℝ) ^ (-(1 / (d : ℝ))) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos hn0 _
  have hcd : c ^ d = (n : ℝ)⁻¹ := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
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
  exact hp

/-- The homogeneous upper tail at the base `a` is summable: translation invariance and
`chain_shape_complete`. -/
theorem homog_upper_summable {d : ℕ} [NeZero d] (hTal : TalagrandProductConcentrationInput)
    (k : Fin d) (s : Bool) (g : Space d → ℝ) (hg : IsConeChainShape (linfCone k s) g)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) (hgq : 0 < g q)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Y : ℕ → Ω' → Set (Space d))
    (hY : ∀ n : ℕ, 1 ≤ n →
      IsPoissonPointProcess P' (Y n) (poissonIntensity (Set.univ : Set (Space d)) n))
    (a : Space d) (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => P'.real {ω' | (coneLongestChain (linfCone k s)
      (Y n ω' ∩ transInterval (linfCone k s) q a)).toNat ∈ upperCount (g q) ε d n}) := by
  have hX' : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P'
      (fun ω' => (fun z : Space d => z - a) '' Y n ω')
      (poissonIntensity (Set.univ : Set (Space d)) n) :=
    fun n hn => poisson_translate_intensity_univ (hY n hn) a
  have hS := chain_shape_complete hTal k s g hg q hq hgq P'
    (fun n ω' => (fun z : Space d => z - a) '' Y n ω') hX' ε hε
  refine Summable.of_nonneg_of_le (fun n => measureReal_nonneg) (fun n => ?_) hS
  refine measureReal_mono ?_
  intro ω' hω'
  have key := coneLongestChain_sub_image_inter k s (Y n ω') (coneInterval (linfCone k s) q) a
  simp only [transInterval, upperCount, Set.mem_setOf_eq] at hω' ⊢
  rw [key]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The law of the chain count of `X n` in `B ⊆ U` is at most that of a homogeneous cloud on the
larger set `J ⊇ B`, for an upward closed set of counts. -/
theorem measure_chain_mem_le_of_subset {d : ℕ} [NeZero d] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {U : Set (Space d)} {n : ℕ} {X : Ω → Set (Space d)}
    {Y : Ω' → Set (Space d)}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (hY : IsPoissonPointProcess P' Y (poissonIntensity (Set.univ : Set (Space d)) n))
    {B J : Set (Space d)} (hB : MeasurableSet B) (hbd : Bornology.IsBounded B) (hBU : B ⊆ U)
    (hBJ : B ⊆ J) (hJfin : ∀ᵐ ω' ∂P', (Y ω' ∩ J).Finite) (k : Fin d) (s : Bool) (S : Set ℕ)
    (hS : ∀ m m' : ℕ, m ≤ m' → m ∈ S → m' ∈ S) :
    P {ω | (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat ∈ S} ≤
      P' {ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ J)).toNat ∈ S} := by
  rw [prob_chain_mem_eq_of_subset hX hY hB hbd hBU k s S]
  have hsub : {ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ B)).toNat ∈ S} ⊆
      {ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ J)).toNat ∈ S} ∪
        {ω' | ¬ (Y ω' ∩ J).Finite} := by
    intro ω' hω'
    by_cases hfin : (Y ω' ∩ J).Finite
    · left
      have hle : coneLongestChain (linfCone k s) (Y ω' ∩ B) ≤
          coneLongestChain (linfCone k s) (Y ω' ∩ J) :=
        coneLongestChain_mono_set _ (Set.inter_subset_inter_right _ hBJ)
      have hne : coneLongestChain (linfCone k s) (Y ω' ∩ J) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin.encard_lt_top.ne
          (coneLongestChain_le_encard_of_subset _ _)
      exact hS _ _ (ENat.toNat_le_toNat hle hne) hω'
    · right
      exact hfin
  calc P' {ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ B)).toNat ∈ S}
      ≤ P' ({ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ J)).toNat ∈ S} ∪
          {ω' | ¬ (Y ω' ∩ J).Finite}) := measure_mono hsub
    _ ≤ P' {ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ J)).toNat ∈ S} +
          P' {ω' | ¬ (Y ω' ∩ J).Finite} := measure_union_le _ _
    _ = P' {ω' | (coneLongestChain (linfCone k s) (Y ω' ∩ J)).toNat ∈ S} := by
      rw [ae_iff.1 hJfin, add_zero]

/-- A summable sequence of real probabilities has a finite total measure of the events. -/
theorem tsum_measure_ne_top_of_summable_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : ℕ → Set α} (h : Summable (fun n => μ.real (E n))) :
    (∑' n, μ (E n)) ≠ ⊤ := by
  have h1 : ∀ n, μ (E n) = ((μ.real (E n)).toNNReal : ENNReal) := fun n =>
    (ENNReal.ofReal_toReal (measure_ne_top μ (E n))).symm
  have h2 : Summable (fun n => (μ.real (E n)).toNNReal) :=
    NNReal.summable_coe.1 (by simpa [Real.coe_toNNReal _ measureReal_nonneg] using h)
  have h3 := ENNReal.tsum_coe_ne_top_iff_summable.2 h2
  rw [tsum_congr h1]
  exact h3

/-- **(G) from Talagrand.** The uncontained-base upper chain bound holds, carrying the Talagrand input as
a hypothesis. -/
theorem coneGapUpper_uncontained_of_talagrand (hTal : TalagrandProductConcentrationInput) :
    Thm81UncontainedBaseUpperChain.{v} := by
  intro d hd g hg U hU hUb Ω _ P _ X hX ks q hq a ε hε
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨Ω', mΩ', P', hP', Y, hY⟩ := exists_poisson_univ_family (d := d) (by omega)
  have hJm := measurableSet_transInterval ks.1 ks.2 q a
  have hJb := isBounded_transInterval ks.1 ks.2 q a
  have hBm : MeasurableSet (transInterval (linfCone ks.1 ks.2) q a ∩ U) :=
    hJm.inter hU.measurableSet
  have hBb : Bornology.IsBounded (transInterval (linfCone ks.1 ks.2) q a ∩ U) :=
    hJb.subset Set.inter_subset_left
  have hBU : transInterval (linfCone ks.1 ks.2) q a ∩ U ⊆ U := Set.inter_subset_right
  have hBJ : transInterval (linfCone ks.1 ks.2) q a ∩ U ⊆ transInterval (linfCone ks.1 ks.2) q a :=
    Set.inter_subset_left
  have hμJ : ∀ n : ℕ, poissonIntensity (Set.univ : Set (Space d)) n
      (transInterval (linfCone ks.1 ks.2) q a) < ⊤ := by
    intro n
    rw [poissonIntensity_univ_eq_smul, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJb.measure_lt_top
  have hYfin : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ ω' ∂P', (Y n ω' ∩ transInterval (linfCone ks.1 ks.2) q a).Finite :=
    fun n hn => poisson_ae_finite_inter (hY n hn) hJm (hμJ n)
  have hsumE := homog_upper_summable hTal ks.1 ks.2 (g ks) (hg ks).1 q hq
    ((hg ks).2.2.1 q hq) P' Y hY a ε hε
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Set Ω, ∀ n ω, ω ∈ F n ↔
      (coneLongestChain (linfCone ks.1 ks.2)
        (X n ω ∩ (transInterval (linfCone ks.1 ks.2) q a ∩ U))).toNat ∈
          upperCount (g ks q) ε d n :=
    ⟨fun n => {ω | (coneLongestChain (linfCone ks.1 ks.2)
        (X n ω ∩ (transInterval (linfCone ks.1 ks.2) q a ∩ U))).toNat ∈ upperCount (g ks q) ε d n},
      fun n ω => Iff.rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set Ω', ∀ n ω', ω' ∈ E n ↔
      (coneLongestChain (linfCone ks.1 ks.2)
        (Y n ω' ∩ transInterval (linfCone ks.1 ks.2) q a)).toNat ∈ upperCount (g ks q) ε d n :=
    ⟨fun n => {ω' | (coneLongestChain (linfCone ks.1 ks.2)
        (Y n ω' ∩ transInterval (linfCone ks.1 ks.2) q a)).toNat ∈ upperCount (g ks q) ε d n},
      fun n ω' => Iff.rfl⟩
  have hEeq : ∀ n, E n = {ω' | (coneLongestChain (linfCone ks.1 ks.2)
      (Y n ω' ∩ transInterval (linfCone ks.1 ks.2) q a)).toNat ∈ upperCount (g ks q) ε d n} :=
    fun n => Set.ext (hE n)
  have hFeq : ∀ n, F n = {ω | (coneLongestChain (linfCone ks.1 ks.2)
      (X n ω ∩ (transInterval (linfCone ks.1 ks.2) q a ∩ U))).toNat ∈ upperCount (g ks q) ε d n} :=
    fun n => Set.ext (hF n)
  have hEsum : Summable (fun n => P'.real (E n)) := by
    simp only [hEeq]
    exact hsumE
  have hcomp : ∀ n : ℕ, 1 ≤ n → P (F n) ≤ P' (E n) := by
    intro n hn
    rw [hFeq n, hEeq n]
    exact measure_chain_mem_le_of_subset (hX n hn) (hY n hn) hBm hBb hBU hBJ (hYfin n hn)
      ks.1 ks.2 (upperCount (g ks q) ε d n) (upperCount_upward _ _ _ _)
  have hsumP : (∑' n, P' (E n)) ≠ ⊤ := tsum_measure_ne_top_of_summable_real hEsum
  have hsumF : (∑' m : ℕ, P (F (m + 1))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hsumP ?_
    exact le_trans (ENNReal.tsum_le_tsum fun m => hcomp (m + 1) (by omega))
      (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) (fun n => P' (E n)))
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ F (m + 1) := ae_eventually_notMem hsumF
  filter_upwards [coneGap_ae_finite_inside hU hUb X hX, hBC] with ω hfin hbc
  have hev : ∀ᶠ n in atTop, ω ∉ F n := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hbc
    refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    have h := hN (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at h
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hnF hn1
  obtain ⟨-, hsubU⟩ := hfin n hn1
  have hXJ : X n ω ∩ transInterval (linfCone ks.1 ks.2) q a =
      X n ω ∩ (transInterval (linfCone ks.1 ks.2) q a ∩ U) := by
    ext w
    constructor
    · rintro ⟨hw, hwJ⟩
      exact ⟨hw, hwJ, hsubU hw⟩
    · rintro ⟨hw, hwJ, -⟩
      exact ⟨hw, hwJ⟩
  have hnot : ¬ ((coneLongestChain (linfCone ks.1 ks.2)
      (X n ω ∩ (transInterval (linfCone ks.1 ks.2) q a ∩ U))).toNat ∈ upperCount (g ks q) ε d n) :=
    fun h => hnF ((hF n ω).2 h)
  have hle : (n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone ks.1 ks.2)
        (X n ω ∩ (transInterval (linfCone ks.1 ks.2) q a ∩ U))).toNat : ℝ) ≤ g ks q + ε :=
    not_lt.1 hnot
  show (n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone ks.1 ks.2)
        (X n ω ∩ transInterval (linfCone ks.1 ks.2) q a)).toNat : ℝ) ≤ g ks q + ε
  rw [hXJ]
  exact hle

end ParetoPeeling.HigherDim
