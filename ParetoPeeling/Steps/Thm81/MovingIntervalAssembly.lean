import ParetoPeeling.Steps.Thm81.MovingIntervalGeom
import ParetoPeeling.Steps.Thm81.MovingIntervalBC
import ParetoPeeling.Steps.Thm81.MovingIntervalAux
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure
import ParetoPeeling.Steps.Thm81.MovingIntervalBounds

/-! # Enclosure assembly for the moving-interval chain bounds (L6)

For a cone `K = linfCone k s`, a point `q` of its interior and a point `x` with `x + [0,q]_K ⊆ U`,
the normalized longest chains of `X n` in the translates `y + [0,q]_K`, `dist y x < ρ`, converge
uniformly to `g q`, almost surely. The proof takes two rational data, one enclosing and one
enclosed, with the translates sandwiched between them (`MovingIntervalGeom`); their almost-sure
bounds come from `moving_data_ae_eventually`. The upper semicontinuity of cone intervals (L4) and
the rational density and continuity (L5) are taken as hypotheses. -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

/-- A translated cone interval is measurable and bounded. -/
theorem translate_preimage_measurable_bounded {d : ℕ} (k : Fin d) (s : Bool) (q a : Space d) :
    MeasurableSet ((fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q) ∧
      Bornology.IsBounded ((fun z : Space d => z - a) ⁻¹' coneInterval (linfCone k s) q) := by
  refine ⟨(isClosed_coneInterval_linf k s q).measurableSet.preimage
    (measurable_id.sub_const a), ?_⟩
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 (isBounded_coneInterval_linf k s q)
  refine isBounded_iff_forall_norm_le.2 ⟨C₀ + ‖a‖, fun z hz => ?_⟩
  have h1 := hC₀ (z - a) hz
  calc ‖z‖ = ‖(z - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ C₀ + ‖a‖ := by linarith

/-- A finite cone-chain set has finite (non-`⊤`) longest chain. -/
theorem coneLongestChain_ne_top_of_finite {d : ℕ} (K : Set (Space d)) {A : Set (Space d)}
    (hA : A.Finite) : coneLongestChain K A ≠ ⊤ := by
  rw [coneLongestChain_eq_chainHeight]
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.2 hA) (Set.chainHeight_le_encard A _)

/-- A Poisson cloud of intensity `poissonIntensity U n` has finite mass on a bounded measurable
set (the restriction to `U` only decreases the mass). -/
theorem poissonIntensity_U_lt_top' {d : ℕ} {U B : Set (Space d)} (n : ℕ)
    (hB : MeasurableSet B) (hbd : Bornology.IsBounded B) :
    poissonIntensity U n B < ⊤ := by
  unfold poissonIntensity
  rw [withDensity_const, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt (measure_mono inter_subset_left) hbd.measure_lt_top)

/-- **Enclosure assembly (L6).** Given the upper semicontinuity of cone intervals (L4) and the
rational density and continuity (L5), the moving-interval chain bounds hold for one cone. -/
theorem moving_interval_bounds_of_cone {d : ℕ} [NeZero d]
    (hTal : TalagrandProductConcentrationInput)
    (hL4 : Thm81ConeIntervalUpperSemicont) (hL5a : Thm81RationalDenseLinf)
    (hL5b : Thm81ShapeContinuousLinf)
    (k : Fin d) (s : Bool) (g : Space d → ℝ) (hg : IsConeChainShape (linfCone k s) g)
    (hcont : ContinuousOn g (linfCone k s))
    (hpos : ∀ q ∈ interior (linfCone k s), 0 < g q)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set (Space d)) (hU : IsOpen U) (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    (q : Space d) (hq : q ∈ interior (linfCone k s)) (x : Space d)
    (hx : ∀ z ∈ coneInterval (linfCone k s) q, x + z ∈ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ y : Space d, dist y x < ρ → ∀ z ∈ coneInterval (linfCone k s) q, y + z ∈ U) ∧
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ y : Space d, dist y x < ρ →
        |(n : ℝ) ^ (-(1 / (d : ℝ))) * ((coneLongestChain (linfCone k s)
          (X n ω ∩ (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) -
          g q| ≤ ε := by
  -- the compact translate `x + [0,q]_K` and its sup-norm neighbourhood inside `U`
  have hIc : IsCompact (coneInterval (linfCone k s) q) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_coneInterval_linf k s q)
      (isBounded_coneInterval_linf k s q)
  have hCc : IsCompact ((fun u : Space d => x + u) '' coneInterval (linfCone k s) q) :=
    hIc.image (continuous_const.add continuous_id)
  have hCU : (fun u : Space d => x + u) '' coneInterval (linfCone k s) q ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    exact hx u hu
  obtain ⟨δU, hδU, hUnbhd⟩ := exists_linf_nbhd_of_compact hCc hU hCU
  -- upper semicontinuity of the cone interval in its endpoint, at `q`
  obtain ⟨η4, hη4, hL4q⟩ := hL4 d k s q (δU / 2) (half_pos hδU)
  -- continuity of the shape at `q`
  obtain ⟨δg, hδg, hgnear⟩ := hL5b d k s g q hcont hq (ε / 2) (half_pos hε)
  -- a margin of `q` inside the cone, and the scale `κ`
  obtain ⟨μ, hμ, hμσ, hμj⟩ := exists_margin_of_mem_interior hq
  set κ : ℝ := min (min (μ / 4) (δU / 4)) (min (η4 / 4) (δg / 4)) with hκdef
  have hκ : 0 < κ := lt_min (lt_min (div_pos hμ (by norm_num)) (div_pos hδU (by norm_num)))
    (lt_min (div_pos hη4 (by norm_num)) (div_pos hδg (by norm_num)))
  have hκμ : κ ≤ μ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hκδU : κ ≤ δU / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hκη : κ ≤ η4 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hκg : κ ≤ δg / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- rational data: enclosing `(A, R)` and enclosed `(A', R')`
  obtain ⟨a₁, ha₁⟩ := hL5a d (x - κ • unitDir k s) (κ / 8) (div_pos hκ (by norm_num))
  obtain ⟨r₁, hr₁⟩ := hL5a d (q + (3 * κ) • unitDir k s) (κ / 8) (div_pos hκ (by norm_num))
  obtain ⟨a₂, ha₂⟩ := hL5a d (x + κ • unitDir k s) (κ / 8) (div_pos hκ (by norm_num))
  obtain ⟨r₂, hr₂⟩ := hL5a d (q + (-(3 * κ)) • unitDir k s) (κ / 8) (div_pos hκ (by norm_num))
  set A : Space d := ratPoint a₁ with hAdef
  set R : Space d := ratPoint r₁ with hRdef
  set A' : Space d := ratPoint a₂ with hA'def
  set R' : Space d := ratPoint r₂ with hR'def
  have hR : R ∈ interior (linfCone k s) := mem_interior_of_near_outer hμ hμσ hμj hκ hr₁
  have hR' : R' ∈ interior (linfCone k s) := mem_interior_of_near_inner hμσ hμj hκ hκμ hr₂
  -- size estimates on the data
  have hsmul (c : ℝ) : linfNorm (c • unitDir k s) ≤ |c| := linfNorm_smul_unitDir_le k s c
  have hRq4 : linfNorm (R - q) < η4 := by
    have e : R - q = (R - (q + (3 * κ) • unitDir k s)) + (3 * κ) • unitDir k s := by abel
    rw [e]
    refine lt_of_le_of_lt (linfNorm_add_le' _ _) ?_
    have := hsmul (3 * κ)
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hRqg : linfNorm (R - q) < δg := by
    have e : R - q = (R - (q + (3 * κ) • unitDir k s)) + (3 * κ) • unitDir k s := by abel
    rw [e]
    refine lt_of_le_of_lt (linfNorm_add_le' _ _) ?_
    have := hsmul (3 * κ)
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hR'qg : linfNorm (R' - q) < δg := by
    have e : R' - q = (R' - (q + (-(3 * κ)) • unitDir k s)) + (-(3 * κ)) • unitDir k s := by
      abel
    rw [e]
    refine lt_of_le_of_lt (linfNorm_add_le' _ _) ?_
    have := hsmul (-(3 * κ))
    rw [abs_neg, abs_of_pos (by linarith)] at this
    linarith
  have hAx : linfNorm (A - x) < δU / 2 := by
    have e : A - x = (A - (x - κ • unitDir k s)) - (κ • unitDir k s) := by abel
    rw [e]
    refine lt_of_le_of_lt (linfNorm_sub_le' _ _) ?_
    have := hsmul κ
    rw [abs_of_pos hκ] at this
    linarith
  -- the outer data lie in `U`
  have hBout : (fun w : Space d => w - A) ⁻¹' coneInterval (linfCone k s) R ⊆ U := by
    intro w hw
    have hw' : w - A ∈ coneInterval (linfCone k s) R := hw
    obtain ⟨u, hu, hnear⟩ := hL4q R hRq4 (w - A) hw'
    apply hUnbhd (x + u) ⟨u, hu, rfl⟩ w
    have e : w - (x + u) = (A - x) + ((w - A) - u) := by abel
    rw [e]
    refine lt_of_le_of_lt (linfNorm_add_le' _ _) ?_
    linarith
  -- the inner data lie in `x + [0,q]_K ⊆ U`
  have hy0 : linfNorm (x - x) < κ / 8 := by
    rw [sub_self]
    have h0 : linfNorm (0 : Space d) = 0 := by simp [linfNorm]
    rw [h0]
    exact div_pos hκ (by norm_num)
  have hBin : (fun w : Space d => w - A') ⁻¹' coneInterval (linfCone k s) R' ⊆ U := by
    intro w hw
    have hw2 := coneInterval_translate_subset_inner hκ ha₂ hr₂ hy0 hw
    have hw3 : w - x ∈ coneInterval (linfCone k s) q := hw2
    have := hx (w - x) hw3
    simpa using this
  -- almost-sure bounds for the two data, from L3
  have hBCout := moving_data_ae_eventually hTal k s g hg R hR (hpos R hR) P U X hX A hBout
    (ε / 2) (half_pos hε)
  have hBCin := moving_data_ae_eventually hTal k s g hg R' hR' (hpos R' hR') P U X hX A' hBin
    (ε / 2) (half_pos hε)
  -- almost-sure finiteness of the enclosing clouds, so that `toNat` is monotone
  have hfin : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      (X n ω ∩ (fun w : Space d => w - A) ⁻¹' coneInterval (linfCone k s) R).Finite := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [poisson_ae_finite_inter (hX n hn)
        (translate_preimage_measurable_bounded k s R A).1
        (poissonIntensity_U_lt_top' (U := U) n (translate_preimage_measurable_bounded k s R A).1
          (translate_preimage_measurable_bounded k s R A).2)] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hn
  -- the radius
  refine ⟨min (κ / 8) δU, lt_min (div_pos hκ (by norm_num)) hδU, ?_, ?_⟩
  · intro y hy z hz
    apply hUnbhd (x + z) ⟨z, hz, rfl⟩ (y + z)
    have e : y + z - (x + z) = y - x := by abel
    rw [e]
    have h1 : linfNorm (y - x) ≤ dist y x := by
      rw [dist_eq_norm]
      exact linfNorm_le_norm_euclid _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hy (min_le_right _ _))
  · filter_upwards [hBCout, hBCin, hfin] with ω hωo hωi hωf
    filter_upwards [hωo.and (hωi.and (eventually_ge_atTop 1))] with n hn
    obtain ⟨h1, h2, hn1⟩ := hn
    intro y hy
    have hy1 : linfNorm (y - x) < κ / 8 := by
      have h1' : linfNorm (y - x) ≤ dist y x := by
        rw [dist_eq_norm]
        exact linfNorm_le_norm_euclid _
      exact lt_of_le_of_lt h1' (lt_of_lt_of_le hy (min_le_left _ _))
    have hTo : (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q ⊆
        (fun w : Space d => w - A) ⁻¹' coneInterval (linfCone k s) R :=
      coneInterval_translate_subset_outer hκ ha₁ hr₁ hy1
    have hBi : (fun w : Space d => w - A') ⁻¹' coneInterval (linfCone k s) R' ⊆
        (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q :=
      coneInterval_translate_subset_inner hκ ha₂ hr₂ hy1
    have hfinO := coneLongestChain_ne_top_of_finite (linfCone k s) (hωf n hn1)
    have hmonoO : coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q) ≤
        coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - A) ⁻¹' coneInterval (linfCone k s) R) :=
      coneLongestChain_mono_set _ (Set.inter_subset_inter_right _ hTo)
    have hmonoI : coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - A') ⁻¹' coneInterval (linfCone k s) R') ≤
        coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q) :=
      coneLongestChain_mono_set _ (Set.inter_subset_inter_right _ hBi)
    have hTne : coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q) ≠ ⊤ :=
      ne_top_of_le_ne_top hfinO hmonoO
    have hNatO : ((coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) ≤
        ((coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - A) ⁻¹' coneInterval (linfCone k s) R)).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_le_toNat hmonoO hfinO
    have hNatI : ((coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - A') ⁻¹' coneInterval (linfCone k s) R')).toNat : ℝ) ≤
        ((coneLongestChain (linfCone k s)
        (X n ω ∩ (fun w : Space d => w - y) ⁻¹' coneInterval (linfCone k s) q)).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_le_toNat hmonoI hTne
    have hc0 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hcO := mul_le_mul_of_nonneg_left hNatO hc0
    have hcI := mul_le_mul_of_nonneg_left hNatI hc0
    have hgR := abs_lt.1 (hgnear R hRqg)
    have hgR' := abs_lt.1 (hgnear R' hR'qg)
    have hb1 := abs_le.1 h1
    have hb2 := abs_le.1 h2
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [hcI, hb2.1, hgR'.1]
    · linarith [hcO, hb1.2, hgR.2]

universe v

/-- **The moving-interval chain bounds (Prop `Thm81MovingIntervalBounds`).** Given the two named
auxiliary inputs L4 and L5 and the Talagrand input (explicit hypothesis), the bounds hold for every
dimension `d ≥ 2`, every normalized family of shapes and every probability space. -/
theorem thm81MovingIntervalBounds_holds (hTal : TalagrandProductConcentrationInput)
    (hL4 : Thm81ConeIntervalUpperSemicont) (hL5a : Thm81RationalDenseLinf)
    (hL5b : Thm81ShapeContinuousLinf) : Thm81MovingIntervalBounds.{v} := by
  intro d hd g hg U hU hbd Ω _ P _ X hX ks q hq x hx ε hε
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨ρ, hρ, hcontρ, hae⟩ := moving_interval_bounds_of_cone hTal hL4 hL5a hL5b ks.1 ks.2 (g ks)
    (hg ks).1 (hg ks).2.1 (fun q hq => (hg ks).2.2.1 q hq) P U hU X hX q hq x hx ε hε
  exact ⟨ρ, hρ, hcontρ, hae⟩

end ParetoPeeling.HigherDim
