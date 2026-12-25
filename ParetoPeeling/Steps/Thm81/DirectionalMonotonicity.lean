import ParetoPeeling.Steps.Thm81.ExpectedSuperadditivity

/-! Monotonicity and real-time limits of expected cone chains. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- A signed cone is closed under nonnegative real scalar multiplication. -/
theorem linfCone_smul_mem {d : ℕ} (k : Fin d) (s : Bool) {q : Space d}
    (hq : q ∈ linfCone k s) {t : ℝ} (ht : 0 ≤ t) : t • q ∈ linfCone k s := by
  have hn : linfNorm (t • q) = t * linfNorm q := by
    simp [linfNorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  change (if s then q k else -q k) = linfNorm q at hq
  change (if s then (t • q) k else -(t • q) k) = linfNorm (t • q)
  rw [hn]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at * <;> nlinarith

/-- For comparable vectors, expected longest-chain length is monotone. -/
theorem poisson_volume_linf_expected_chain_mono {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (k : Fin d) (s : Bool) (q r : Space d)
    (hq : q ∈ linfCone k s) (hr : r - q ∈ linfCone k s) :
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) ∂P) ≤
    ∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) r)).toNat : ℝ) ∂P := by
  have h := poisson_volume_linf_expected_chain_superadditive hX k s q (r - q) hq hr
  have hnonneg : 0 ≤ ∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) (r - q))).toNat : ℝ) ∂P := by
    apply integral_nonneg
    intro ω
    exact Nat.cast_nonneg _
  have hqr : q + (r - q) = r := by abel
  rw [hqr] at h
  linarith

/-- Given a linear expected-chain bound, the directional expected shape limit
holds along all positive real scales. -/
theorem poisson_volume_linf_expected_chain_real_limit {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (k : Fin d) (s : Bool) (q : Space d) (hq : q ∈ linfCone k s)
    (hb : BddAbove (Set.range fun n : ℕ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) ((n : ℝ) • q))).toNat : ℝ) ∂P) / n)) :
    ∃ L : ℝ, Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) / t)
        atTop (𝓝 L) := by
  let F : ℝ → ℝ := fun t => if 0 ≤ t then
    ∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P else 0
  have hnonneg (t : ℝ) : 0 ≤ F t := by
    dsimp [F]
    split_ifs
    · exact integral_nonneg fun ω => Nat.cast_nonneg _
    · exact le_rfl
  have hmono : Monotone F := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb' : 0 ≤ b := le_trans ha hab
      simp only [F, if_pos ha, if_pos hb']
      apply poisson_volume_linf_expected_chain_mono hX k s (a • q) (b • q)
      · exact linfCone_smul_mem k s hq ha
      · rw [← sub_smul]
        exact linfCone_smul_mem k s hq (sub_nonneg.mpr hab)
    · simpa [F, ha] using hnonneg b
  obtain ⟨L, hL, _⟩ := poisson_volume_linf_expected_chain_directional_limit hX k s q hq hb
  have hnat : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 L) := by
    simpa [F] using hL
  have hreal := normalized_tendsto_real_of_nat F hmono L hnat
  refine ⟨L, hreal.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [F, ht]

/-- Positive homogeneity follows directly from a directional expected shape
limit by rescaling time. -/
theorem poisson_volume_linf_expected_chain_limit_smul {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Set (Space d)} (k : Fin d) (s : Bool) (q : Space d)
    (c L : ℝ) (hc : 0 < c)
    (hL : Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) / t)
        atTop (𝓝 L)) :
    Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • (c • q)))).toNat : ℝ) ∂P) / t)
        atTop (𝓝 (c * L)) := by
  have hm : Tendsto (fun t : ℝ => t * c) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hc).2 tendsto_id
  have ht := (hL.comp hm).const_mul c
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, smul_smul]
  field_simp

/-- Directional expected shape limits inherit superadditivity. -/
theorem poisson_volume_linf_expected_chain_limit_add {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (k : Fin d) (s : Bool) (q r : Space d) (hq : q ∈ linfCone k s)
    (hr : r ∈ linfCone k s) (Lq Lr Lsum : ℝ)
    (hLq : Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) / t)
        atTop (𝓝 Lq))
    (hLr : Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • r))).toNat : ℝ) ∂P) / t)
        atTop (𝓝 Lr))
    (hLsum : Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • (q + r)))).toNat : ℝ) ∂P) / t)
        atTop (𝓝 Lsum)) : Lq + Lr ≤ Lsum := by
  apply le_of_tendsto_of_tendsto (hLq.add hLr) hLsum
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h := poisson_volume_linf_expected_chain_superadditive hX k s (t • q) (t • r)
    (linfCone_smul_mem k s hq ht) (linfCone_smul_mem k s hr ht)
  rw [← smul_add] at h
  simpa only [← add_div] using div_le_div_of_nonneg_right h ht

end ParetoPeeling.HigherDim
