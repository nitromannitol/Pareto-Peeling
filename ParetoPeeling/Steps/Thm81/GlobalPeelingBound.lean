import ParetoPeeling.Steps.Thm81.DominatedRootScale
import ParetoPeeling.Steps.Thm81.UpperPeelingBounds
import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! Uniform upper bounds for rescaled peeling heights on bounded domains. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Eventual Poisson hypotheses suffice for the linear-image root-scale estimate. -/
theorem poisson_exists_ae_eventually_linearImage_rootScale_chainHeight_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d))
    (A : Space d ≃ₗ[ℝ] Space d) (a q : Space d) (hq : ∀ j, 0 ≤ q j)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' ((A '' Y n ω) ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  classical
  let C : ℝ := |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|
  have hp : ∀ᶠ n in atTop, ∃ ν : Measure (Space d),
      IsPoissonPointProcess P (fun ω => A '' Y n ω) ν ∧
        ν ≤ ENNReal.ofReal ((n : ℝ) * C) • volume := by
    filter_upwards [hY] with n hn
    exact poisson_map_linearEquiv_dominated (n : ℝ) (Nat.cast_nonneg n) hn
      (poissonIntensity_le_homogeneous U n) A
  let μ : ℕ → Measure (Space d) := fun n => if h : ∃ ν : Measure (Space d),
      IsPoissonPointProcess P (fun ω => A '' Y n ω) ν ∧
        ν ≤ ENNReal.ofReal ((n : ℝ) * C) • volume then Classical.choose h else 0
  apply poisson_exists_ae_dominated_rootScale_chainHeight_lt hd (fun n ω => A '' Y n ω)
    μ C (abs_nonneg _) a q hq
  filter_upwards [hp] with n hn
  simpa only [μ, dif_pos hn] using Classical.choose_spec hn

/-- Bounded-domain Poisson peeling heights are almost surely eventually
uniformly bounded at root scale. -/
theorem poisson_exists_ae_eventually_uniform_peeling_bound {d : ℕ} (i : Fin d) (s : Bool)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ x, rescaledHeight linfNorm n (X n ω) x ≤ C := by
  let A := signedConeOrthantEquiv i s
  have hb : Bornology.IsBounded (A '' U) := A.toLinearMap.toContinuousLinearMap.lipschitz.isBounded_image hbd
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let B : ℝ := max R 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let a : Space d := WithLp.toLp 2 (fun _ => -B)
  let q : Space d := WithLp.toLp 2 (fun _ => 2 * B)
  have hq : ∀ j, 0 ≤ q j := by intro j; change 0 ≤ 2 * B; linarith
  have hsub : A '' U ⊆ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)} := by
    intro z hz j
    have hn := hR z hz
    have hj := PiLp.norm_apply_le z j
    have hz' : |z j| ≤ B := le_trans hj (le_trans hn (le_max_left _ _))
    change -B ≤ z j ∧ z j ≤ -B + 2 * B
    constructor <;> linarith [abs_le.mp hz']
  obtain ⟨C, hC, hchain⟩ := poisson_exists_ae_eventually_linearImage_rootScale_chainHeight_lt
    (Nat.zero_lt_of_lt i.isLt) X U A a q hq
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hX n hn)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hchain, poisson_ae_all_finite_subset hU hbd X hX] with ω hc hf
  filter_upwards [hc, eventually_ge_atTop 1] with n hn hn1 x
  have hfin := (hf n hn1).1
  have hsup := (hf n hn1).2
  have heq : (A '' X n ω) ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)} = A '' X n ω :=
    inter_eq_left.mpr (image_subset_iff.mpr fun z hz => hsub ⟨z, hsup hz, rfl⟩)
  rw [heq] at hn
  have hmap : WithLp.ofLp '' (A '' X n ω) = signedConeOrthantMap i s '' X n ω := by
    ext z
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨A w, ⟨w, hw, rfl⟩, rfl⟩
  rw [hmap] at hn
  have hnat : ((signedConeOrthantMap i s '' X n ω).chainHeight (· ≤ ·)).toNat ≤
      ⌊C * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ := by
    exact ENat.toNat_le_toNat (le_of_lt hn) (by simp)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hbound : (((signedConeOrthantMap i s '' X n ω).chainHeight (· ≤ ·)).toNat : ℝ) ≤
      C * (n : ℝ) ^ (1 / (d : ℝ)) := by
    exact (by exact_mod_cast hnat : _ ≤ (⌊C * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℝ)).trans
      (Nat.floor_le (mul_nonneg hC.le hL.le))
  rw [rescaledHeight, Real.rpow_neg hnpos.le]
  have hm := mul_le_mul_of_nonneg_left (heightReal_le_orthant_chainHeight i s hfin x) (inv_nonneg.mpr hL.le)
  have hm' := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hL.le)
  calc
    _ ≤ _ := hm
    _ ≤ _ := hm'
    _ = C := by field_simp

/-- The upper half-relaxed peeling limit is almost surely uniformly bounded. -/
theorem poisson_exists_ae_upperPeelingLimit_bounded {d : ℕ} (i : Fin d) (s : Bool)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P, ∀ x,
      upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x ≤ (C : EReal) := by
  obtain ⟨C, hC, h⟩ := poisson_exists_ae_eventually_uniform_peeling_bound i s hU hbd X hX
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with ω hω x
  exact upperHalfRelaxedLimit_le_of_eventually_uniform _ hω x

end ParetoPeeling.HigherDim
