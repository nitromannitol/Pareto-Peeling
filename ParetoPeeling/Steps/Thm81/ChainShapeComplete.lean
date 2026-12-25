import ParetoPeeling.Steps.Thm81.NatMeanMedian
import ParetoPeeling.Steps.Thm81.StretchedExponential
import ParetoPeeling.Steps.Thm81.PoissonIntensityConcentration
import ParetoPeeling.Steps.Thm81.ExpectedSuperadditivity
import ParetoPeeling.Steps.Thm81.ProjectionInjectivity
import ParetoPeeling.Steps.Thm81.PoissonVolumeExistence
import ParetoPeeling.Steps.Thm81.MedianExpectation
import ParetoPeeling.Steps.Thm81.NaturalMedian
import ParetoPeeling.Steps.Thm81.PoissonMapping
import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity
import ParetoPeeling.Steps.Thm81.Chains
import ParetoPeeling.Statements.Thm81Replacement

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- Intensity `n` on the whole space is `n` times Lebesgue measure. -/
theorem poissonIntensity_univ_eq_smul {d : ℕ} (n : ℕ) :
    poissonIntensity (Set.univ : Set (Space d)) n =
      ENNReal.ofReal (n : ℝ) • (volume : Measure (Space d)) := by
  unfold poissonIntensity
  rw [Measure.restrict_univ, withDensity_const]

/-- Positive scalings preserve the signed cones. -/
theorem linfCone_smul_iff {d : ℕ} (k : Fin d) (s : Bool) {c : ℝ} (hc : 0 < c) (v : Space d) :
    c • v ∈ linfCone k s ↔ v ∈ linfCone k s := by
  constructor
  · intro h
    have h' := linfCone_smul_mem k s h (t := c⁻¹) (inv_nonneg.2 hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h'
  · intro h
    exact linfCone_smul_mem k s h hc.le

/-- A positive scaling of a Poisson cloud of intensity `n` has unit intensity when `c ^ d = n`. -/
theorem poisson_scale_to_unit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)} {n : ℕ} (hn : 1 ≤ n)
    (hX : IsPoissonPointProcess P X (poissonIntensity (Set.univ : Set (Space d)) n))
    (c : ℝ) (hc : 0 < c) (hcd : c ^ d = (n : ℝ)) :
    IsPoissonPointProcess P (fun ω => (fun x : Space d => c • x) '' X ω) volume := by
  let e : Space d ≃ᵐ Space d := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have he : (e : Space d → Space d) = fun x => c • x := rfl
  have hp := poisson_map_measurableEquiv hX e
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmap : (poissonIntensity (Set.univ : Set (Space d)) n).map e = volume := by
    rw [poissonIntensity_univ_eq_smul, Measure.map_smul]
    have h2 : Measure.map e (volume : Measure (Space d)) =
        ENNReal.ofReal |(c ^ Module.finrank ℝ (Space d))⁻¹| • volume := by
      rw [he]
      exact Measure.map_addHaar_smul volume hc.ne'
    rw [h2, finrank_euclideanSpace_fin, hcd, smul_smul, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), mul_inv_cancel₀ hn0, ENNReal.ofReal_one,
      one_smul]
  rw [hmap] at hp
  rw [← he]
  exact hp

/-- Positive scalings preserve longest cone-chain lengths. -/
theorem coneLongestChain_smul_image {d : ℕ} (k : Fin d) (s : Bool) {c : ℝ} (hc : 0 < c)
    (A : Set (Space d)) :
    coneLongestChain (linfCone k s) ((fun x : Space d => c • x) '' A) =
      coneLongestChain (linfCone k s) A := by
  let e : ConeLE (linfCone k s) ↪r ConeLE (linfCone k s) :=
    { toFun := fun x => c • x
      inj' := fun _ _ h => smul_right_injective (Space d) hc.ne' h
      map_rel_iff' := by
        intro x y
        change c • y - c • x ∈ linfCone k s ↔ y - x ∈ linfCone k s
        rw [← smul_sub]
        exact linfCone_smul_iff k s hc (y - x) }
  simp only [coneLongestChain_eq_chainHeight]
  exact Set.chainHeight_eq_of_relEmbedding A e

/-- Positive scalings carry signed cone intervals to signed cone intervals. -/
theorem coneInterval_linf_smul_image {d : ℕ} (k : Fin d) (s : Bool) {c : ℝ} (hc : 0 < c)
    (q : Space d) :
    (fun x : Space d => c • x) '' coneInterval (linfCone k s) q =
      coneInterval (linfCone k s) (c • q) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(linfCone_smul_iff k s hc x).2 hx.1, ?_⟩
    rw [← smul_sub]
    exact (linfCone_smul_iff k s hc (q - x)).2 hx.2
  · rintro ⟨hy1, hy2⟩
    have hcx : c • (c⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    refine ⟨c⁻¹ • y, ⟨(linfCone_smul_iff k s hc (c⁻¹ • y)).1 (by rw [hcx]; exact hy1), ?_⟩, hcx⟩
    exact (linfCone_smul_iff k s hc (q - c⁻¹ • y)).1 (by rw [smul_sub, hcx]; exact hy2)

/-- The chain in the scaled cloud and interval has the same length as the original chain. -/
theorem coneLongestChain_smul_inter {d : ℕ} (k : Fin d) (s : Bool) {c : ℝ} (hc : 0 < c)
    (X : Set (Space d)) (q : Space d) :
    coneLongestChain (linfCone k s)
        ((fun x : Space d => c • x) '' X ∩ coneInterval (linfCone k s) (c • q)) =
      coneLongestChain (linfCone k s) (X ∩ coneInterval (linfCone k s) q) := by
  rw [← coneInterval_linf_smul_image k s hc q,
    ← Set.image_inter (smul_right_injective (Space d) hc.ne'),
    coneLongestChain_smul_image k s hc]


/-- Monotonicity of `k ↦ k ^ 2 / (a + k)` on nonnegative reals. -/
theorem sq_div_add_le_sq_div_add {a x k : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hk : x ≤ k) :
    x ^ 2 / (a + x) ≤ k ^ 2 / (a + k) := by
  have hxk : 0 < k := lt_of_lt_of_le hx hk
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg ha (mul_nonneg hx.le (sub_nonneg.2 hk)),
    mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hk), mul_nonneg hx.le (sub_nonneg.2 hk)]

/-- A real excess over an integer threshold forces the ceiling step (upper form). -/
theorem ceil_le_of_add_lt {Z m : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (m : ℝ) + x < Z) :
    m + ⌈x⌉₊ ≤ Z := by
  by_contra hcon
  have hlt : Z < m + ⌈x⌉₊ := not_le.1 hcon
  have h1 : Z + 1 ≤ m + ⌈x⌉₊ := hlt
  have h2 : (Z : ℝ) + 1 ≤ (m : ℝ) + (⌈x⌉₊ : ℝ) := by exact_mod_cast h1
  have h3 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  linarith

/-- The symmetric ceiling step (lower form). -/
theorem ceil_le_of_lt_add {Z m : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (Z : ℝ) + x < m) :
    Z + ⌈x⌉₊ ≤ m := by
  by_contra hcon
  have hlt : m < Z + ⌈x⌉₊ := not_le.1 hcon
  have h1 : m + 1 ≤ Z + ⌈x⌉₊ := hlt
  have h2 : (m : ℝ) + 1 ≤ (Z : ℝ) + (⌈x⌉₊ : ℝ) := by exact_mod_cast h1
  have h3 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  linarith

/-- **Deviation bound from tails.** Given the mean within `ε T / 8` of `T g`, the median `m`
within `ε T / 8 + 2` of the mean, and Talagrand-type tails around `m`, the probability that
`Z` deviates from `T g` by more than `ε T` is at most `4 exp(-c₀ T)`. -/
theorem deviation_of_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ} {ε g T : ℝ} (m : ℕ) (hε : 0 < ε)
    (hg : 0 < g) (hT0 : 0 < T) (hT8 : 8 / ε ≤ T)
    (hmean : |(∫ ω, (Z ω : ℝ) ∂P) - T * g| < ε / 8 * T)
    (hmm : |(∫ ω, (Z ω : ℝ) ∂P) - m| ≤ ε / 8 * T + 2)
    (hmC : (m : ℝ) ≤ 2 * (g + ε) * T)
    (hU : ∀ k : ℕ, 1 ≤ k → P.real {ω | m + k ≤ Z ω} ≤
      2 * Real.exp (-((k : ℝ) ^ 2) / (4 * ((m : ℝ) + k))))
    (hL : ∀ k : ℕ, 1 ≤ k → k ≤ m → P.real {ω | Z ω + k ≤ m} ≤
      2 * Real.exp (-((k : ℝ) ^ 2) / (4 * (m : ℝ)))) :
    P.real {ω | ε * T < |(Z ω : ℝ) - T * g|} ≤
      4 * Real.exp (-((ε ^ 2 / (16 * (2 * (g + ε) + ε))) * T)) := by
  set I : ℝ := ∫ ω, (Z ω : ℝ) ∂P with hI
  set c₀ : ℝ := ε ^ 2 / (16 * (2 * (g + ε) + ε)) with hc₀
  have hgε : 0 < g + ε := by linarith
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    apply div_pos (by positivity)
    linarith
  have hεT : 8 ≤ ε * T := by
    have := (div_le_iff₀ hε).1 hT8
    linarith
  set x : ℝ := ε * T / 2 with hx
  have hxpos : 0 < x := by rw [hx]; positivity
  set k : ℕ := ⌈x⌉₊ with hk
  have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hxpos).ne'
  have hkx : x ≤ (k : ℝ) := Nat.le_ceil x
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  -- the median is close to `T g`
  have hmg : |(m : ℝ) - T * g| ≤ ε * T / 2 := by
    have htri := abs_sub_le (m : ℝ) I (T * g)
    have hmm' : |(m : ℝ) - I| ≤ ε / 8 * T + 2 := by rw [abs_sub_comm]; exact hmm
    linarith
  -- event inclusion
  have hsub : {ω | ε * T < |(Z ω : ℝ) - T * g|} ⊆ {ω | m + k ≤ Z ω} ∪ {ω | Z ω + k ≤ m} := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    have hm1 := abs_le.1 hmg
    rcases lt_abs.1 hω with h | h
    · left
      show m + k ≤ Z ω
      apply ceil_le_of_add_lt hxpos.le
      linarith [hm1.2]
    · right
      show Z ω + k ≤ m
      apply ceil_le_of_lt_add hxpos.le
      linarith [hm1.1]
  have hsplit : P.real {ω | ε * T < |(Z ω : ℝ) - T * g|} ≤
      P.real {ω | m + k ≤ Z ω} + P.real {ω | Z ω + k ≤ m} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  -- upper tail exponent
  have hcU : c₀ * T ≤ (k : ℝ) ^ 2 / (4 * ((m : ℝ) + k)) := by
    have hA := sq_div_add_le_sq_div_add (a := 2 * (g + ε) * T) (x := x) (k := (k : ℝ))
      (by positivity) hxpos hkx
    have hB : (k : ℝ) ^ 2 / (2 * (g + ε) * T + k) ≤ (k : ℝ) ^ 2 / ((m : ℝ) + k) :=
      div_le_div_of_nonneg_left (by positivity) (add_pos_of_nonneg_of_pos
        (Nat.cast_nonneg m) hkR) (by linarith)
    have hC : c₀ * T ≤ (1 / 4) * (x ^ 2 / (2 * (g + ε) * T + x)) := by
      have e1 : (1 / 4) * (x ^ 2 / (2 * (g + ε) * T + x)) =
          ε ^ 2 * T / (16 * (2 * (g + ε) + ε / 2)) := by
        rw [hx]
        field_simp
        ring
      have e2 : c₀ * T = ε ^ 2 * T / (16 * (2 * (g + ε) + ε)) := by
        rw [hc₀]
        field_simp
      rw [e1, e2]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have hD : (k : ℝ) ^ 2 / (4 * ((m : ℝ) + k)) = (1 / 4) * ((k : ℝ) ^ 2 / ((m : ℝ) + k)) := by
      field_simp
    rw [hD]
    linarith [hA, hB, hC]
  -- lower tail exponent
  have hcL : k ≤ m → c₀ * T ≤ (k : ℝ) ^ 2 / (4 * (m : ℝ)) := by
    intro hkm
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h1 : x ^ 2 / (4 * (m : ℝ)) ≤ (k : ℝ) ^ 2 / (4 * (m : ℝ)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hxpos.le hkx 2) (by positivity)
    have h2 : x ^ 2 / (4 * (2 * (g + ε) * T)) ≤ x ^ 2 / (4 * (m : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : c₀ * T ≤ x ^ 2 / (4 * (2 * (g + ε) * T)) := by
      have e1 : x ^ 2 / (4 * (2 * (g + ε) * T)) = ε ^ 2 * T / (32 * (g + ε)) := by
        rw [hx]
        field_simp
        ring
      have e2 : c₀ * T = ε ^ 2 * T / (16 * (2 * (g + ε) + ε)) := by
        rw [hc₀]
        field_simp
      rw [e1, e2]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    linarith
  have hbound1 : P.real {ω | m + k ≤ Z ω} ≤ 2 * Real.exp (-(c₀ * T)) := by
    refine (hU k hkpos).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.2
    have h' : -((k : ℝ) ^ 2) / (4 * ((m : ℝ) + k)) = -((k : ℝ) ^ 2 / (4 * ((m : ℝ) + k))) := by
      ring
    rw [h']
    linarith
  have hbound2 : P.real {ω | Z ω + k ≤ m} ≤ 2 * Real.exp (-(c₀ * T)) := by
    by_cases hkm : k ≤ m
    · refine (hL k hkpos hkm).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.2
      have h' : -((k : ℝ) ^ 2) / (4 * (m : ℝ)) = -((k : ℝ) ^ 2 / (4 * (m : ℝ))) := by ring
      rw [h']
      linarith [hcL hkm]
    · have hempty : {ω | Z ω + k ≤ m} = ∅ := by
        ext ω
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        omega
      rw [hempty, measureReal_empty]
      positivity
  calc P.real {ω | ε * T < |(Z ω : ℝ) - T * g|}
      ≤ P.real {ω | m + k ≤ Z ω} + P.real {ω | Z ω + k ≤ m} := hsplit
    _ ≤ 2 * Real.exp (-(c₀ * T)) + 2 * Real.exp (-(c₀ * T)) := add_le_add hbound1 hbound2
    _ = 4 * Real.exp (-((ε ^ 2 / (16 * (2 * (g + ε) + ε))) * T)) := by rw [← hc₀]; ring


/-- Intensity one on the whole space is Lebesgue measure. -/
theorem poissonIntensity_univ_one {d : ℕ} :
    poissonIntensity (Set.univ : Set (Space d)) 1 = volume := by
  rw [poissonIntensity_univ_eq_smul]
  simp

/-- **Unit-cloud deviation bound.** For a unit-intensity Poisson cloud `Y` and large `T`, the
chain length in the cone interval `T q` deviates from `T g(q)` by more than `ε T` with probability
at most `4 exp(-c₀ T)`, where `c₀` does not depend on the law of `Y`. -/
theorem chain_unit_deviation {d : ℕ} [NeZero d] (hTal : TalagrandProductConcentrationInput)
    (k : Fin d) (s : Bool) (g : Space d → ℝ) (hg : IsConeChainShape (linfCone k s) g)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) (hgq : 0 < g q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Y : Ω → Set (Space d)), IsPoissonPointProcess P Y volume →
      P.real {ω | ε * T < |((coneLongestChain (linfCone k s)
          (Y ω ∩ coneInterval (linfCone k s) (T • q))).toNat : ℝ) - T * g q|} ≤
        4 * Real.exp (-((ε ^ 2 / (16 * (2 * (g q + ε) + ε))) * T)) := by
  obtain ⟨Ω₀, hΩ₀, P₀, hP₀, Y₀, hY₀⟩ :=
    exists_poisson_volume (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d)
  letI := hΩ₀
  haveI := hP₀
  have hlim := hg Ω₀ P₀ Y₀ hY₀ q hq
  -- the mean of the chain length does not depend on the unit cloud
  have hmeanLaw : ∀ (T : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Y : Ω → Set (Space d)), IsPoissonPointProcess P Y volume →
      ∫ ω, ((coneLongestChain (linfCone k s) (Y ω ∩ coneInterval (linfCone k s) (T • q))).toNat
        : ℝ) ∂P =
      ∫ ω, ((coneLongestChain (linfCone k s) (Y₀ ω ∩ coneInterval (linfCone k s) (T • q))).toNat
        : ℝ) ∂P₀ := fun T Ω _ P _ Y hY =>
    poisson_volume_linf_expected_chain_eq hY hY₀ _
      ((isClosed_coneInterval_linf k s (T • q)).measurableSet)
      (isBounded_coneInterval_linf k s (T • q)) k s
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1
    (hlim.eventually (Metric.ball_mem_nhds (g q) (show 0 < ε / 8 by positivity)))
  obtain ⟨T₂, hT₂⟩ := natMean_sub_median_le (δ := ε / 8) (C₁ := 2 * (g q + ε))
    (by positivity) (by linarith)
  refine ⟨max (max T₁ 1) (max (8 / ε) T₂), lt_of_lt_of_le one_pos
    (le_trans (le_max_right T₁ 1) (le_max_left _ _)), ?_⟩
  intro T hT Ω _ P _ Y hY
  have hT1' : T₁ ≤ T := le_trans (le_trans (le_max_left T₁ 1) (le_max_left _ _)) hT
  have hT8 : 8 / ε ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hTpos : 0 < T :=
    lt_of_lt_of_le one_pos (le_trans (le_trans (le_max_right T₁ 1) (le_max_left _ _)) hT)
  -- the mean is close to `T g(q)`
  have hball := hT₁ T hT1'
  rw [Real.dist_eq] at hball
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℕ, ∀ ω, Z ω =
      (coneLongestChain (linfCone k s) (Y ω ∩ coneInterval (linfCone k s) (T • q))).toNat :=
    ⟨fun ω => _, fun ω => rfl⟩
  have hZR : ∀ ω, ((coneLongestChain (linfCone k s) (Y ω ∩ coneInterval (linfCone k s) (T • q))).toNat
      : ℝ) = (Z ω : ℝ) := fun ω => by rw [hZ]
  have hmean : |(∫ ω, (Z ω : ℝ) ∂P) - T * g q| < ε / 8 * T := by
    have hmeanEq := hmeanLaw T Ω P Y hY
    have hfun : (fun ω => (Z ω : ℝ)) = fun ω =>
        ((coneLongestChain (linfCone k s) (Y ω ∩ coneInterval (linfCone k s) (T • q))).toNat : ℝ) :=
      funext fun ω => (hZR ω).symm
    rw [hfun, hmeanEq]
    have key : (∫ ω, ((coneLongestChain (linfCone k s) (Y₀ ω ∩ coneInterval (linfCone k s)
        (T • q))).toNat : ℝ) ∂P₀) - T * g q =
        T * ((∫ ω, ((coneLongestChain (linfCone k s) (Y₀ ω ∩ coneInterval (linfCone k s)
        (T • q))).toNat : ℝ) ∂P₀) / T - g q) := by
      field_simp
    rw [key, abs_mul, abs_of_pos hTpos]
    have := mul_lt_mul_of_pos_left hball hTpos
    linarith
  -- integrability, measurability and the median
  have hD : MeasurableSet (coneInterval (linfCone k s) (T • q)) :=
    (isClosed_coneInterval_linf k s (T • q)).measurableSet
  have hbD : Bornology.IsBounded (coneInterval (linfCone k s) (T • q)) :=
    isBounded_coneInterval_linf k s (T • q)
  have hY1 : IsPoissonPointProcess P Y (poissonIntensity (Set.univ : Set (Space d)) 1) := by
    rw [poissonIntensity_univ_one]
    exact hY
  have hr : MeasurableSet {p : Space d × Space d | ConeLE (linfCone k s) p.1 p.2} := by
    have hset : {p : Space d × Space d | ConeLE (linfCone k s) p.1 p.2} =
        (fun p : Space d × Space d => p.2 - p.1) ⁻¹' linfCone k s := rfl
    rw [hset]
    exact (isClosed_linfCone k s).measurableSet.preimage
      (continuous_snd.sub continuous_fst).measurable
  have hZae : AEMeasurable Z P := by
    have h := poisson_volume_linf_chain_aemeasurable hY _ hD hbD k s
    exact h.congr (Filter.Eventually.of_forall fun ω => (hZ ω).symm)
  have hZint : Integrable (fun ω => (Z ω : ℝ)) P := by
    have h := poisson_volume_linf_chain_integrable hY _ hD hbD k s
    exact h.congr (Filter.Eventually.of_forall fun ω => hZR ω)
  obtain ⟨m, hm1, hm2⟩ := exists_nat_median P Z
  have hmC : (m : ℝ) ≤ 2 * (g q + ε) * T := by
    have h1 := nat_median_le_two_mul_integral Z m hZint hm2
    have hεT : 0 ≤ ε * T := by positivity
    have h2 := abs_lt.1 hmean
    nlinarith
  -- the Talagrand tails around the median, transported to `Z`
  have hZset : ∀ j : ℕ, {ω | ((Y ω ∩ coneInterval (linfCone k s) (T • q)).chainHeight
      (ConeLE (linfCone k s))).toNat ≤ j} = {ω | Z ω ≤ j} := by
    intro j
    ext ω
    simp only [mem_setOf_eq, hZ, coneLongestChain_eq_chainHeight]
  have hmed1 : 1 / 2 ≤ P.real {ω | ((Y ω ∩ coneInterval (linfCone k s) (T • q)).chainHeight
      (ConeLE (linfCone k s))).toNat ≤ m} := by
    rw [hZset m]
    exact hm1
  have hmed2 : 1 / 2 ≤ P.real {ω | m ≤ ((Y ω ∩ coneInterval (linfCone k s) (T • q)).chainHeight
      (ConeLE (linfCone k s))).toNat} := by
    have : {ω | m ≤ ((Y ω ∩ coneInterval (linfCone k s) (T • q)).chainHeight
        (ConeLE (linfCone k s))).toNat} = {ω | m ≤ Z ω} := by
      ext ω
      simp only [mem_setOf_eq, hZ, coneLongestChain_eq_chainHeight]
    rw [this]
    exact hm2
  have hU : ∀ j : ℕ, 1 ≤ j → P.real {ω | m + j ≤ Z ω} ≤
      2 * Real.exp (-((j : ℝ) ^ 2) / (4 * ((m : ℝ) + j))) := by
    intro j hj
    have h := poisson_intensity_chain_upper_tail_of_median hTal Set.univ 1 hY1
      (coneInterval (linfCone k s) (T • q)) hD hbD (ConeLE (linfCone k s)) hr (m + j) m
      (by omega) (by omega) hmed1
    have hset : {ω | m + j ≤ Z ω} = {ω | m + j ≤ ((Y ω ∩ coneInterval (linfCone k s) (T • q)).chainHeight
        (ConeLE (linfCone k s))).toNat} := by
      ext ω
      simp only [mem_setOf_eq, hZ, coneLongestChain_eq_chainHeight]
    rw [hset]
    have e : -((((m + j : ℕ) : ℝ) - m) ^ 2) / (4 * ((m + j : ℕ) : ℝ)) =
        -((j : ℝ) ^ 2) / (4 * ((m : ℝ) + j)) := by
      push_cast
      ring
    have h' : 2 * Real.exp (-((((m + j : ℕ) : ℝ) - m) ^ 2) / (4 * ((m + j : ℕ) : ℝ))) =
        2 * Real.exp (-((j : ℝ) ^ 2) / (4 * ((m : ℝ) + j))) := by
      rw [e]
    rw [← h']
    exact h
  have hL : ∀ j : ℕ, 1 ≤ j → j ≤ m → P.real {ω | Z ω + j ≤ m} ≤
      2 * Real.exp (-((j : ℝ) ^ 2) / (4 * (m : ℝ))) := by
    intro j hj hjm
    have hm0 : 0 < m := by omega
    have h := poisson_intensity_chain_lower_tail_of_median hTal Set.univ 1 hY1
      (coneInterval (linfCone k s) (T • q)) hD hbD (ConeLE (linfCone k s)) hr m (m - j) hm0
      (Nat.sub_le m j) hmed2
    have hset : {ω | Z ω + j ≤ m} = {ω | ((Y ω ∩ coneInterval (linfCone k s) (T • q)).chainHeight
        (ConeLE (linfCone k s))).toNat ≤ m - j} := by
      ext ω
      simp only [mem_setOf_eq, hZ, coneLongestChain_eq_chainHeight]
      omega
    rw [hset]
    have e : -(((m : ℝ) - ((m - j : ℕ) : ℝ)) ^ 2) / (4 * (m : ℝ)) =
        -((j : ℝ) ^ 2) / (4 * (m : ℝ)) := by
      rw [Nat.cast_sub hjm]
      ring
    have h' : 2 * Real.exp (-(((m : ℝ) - ((m - j : ℕ) : ℝ)) ^ 2) / (4 * (m : ℝ))) =
        2 * Real.exp (-((j : ℝ) ^ 2) / (4 * (m : ℝ))) := by
      rw [e]
    rw [← h']
    exact h
  -- the mean--median estimate
  have hmm := hT₂ T hT2 Ω P Z m hZae (by linarith [hmC]) hU hL
  simp only [hZR]
  exact deviation_of_tails (Z := Z) m hε hgq hTpos hT8 hmean hmm hmC hU hL

/-- Multiplying a deviation by `T⁻¹` is the deviation of the unnormalized quantity, divided by `T`. -/
theorem lt_abs_inv_mul_iff {T ε w : ℝ} (hT : 0 < T) : ε < |T⁻¹ * w| ↔ ε * T < |w| := by
  rw [abs_mul, abs_of_pos (inv_pos.2 hT), lt_inv_mul_iff₀ hT]
  constructor <;> intro h <;> linarith

/-- **Complete convergence of the normalized cone-chain length on a fixed interval** (THM81
(S), with `a = 0`). For homogeneous Poisson clouds `X n` of intensity `n`, `n ≥ 1`, and `q` in the
interior of a signed cone with normalized shape `g`, the sequence
`n ^ (-1/d) · ℓ_K(X n ∩ [0, q]_K)` converges completely to `g q`. The Talagrand input is an
explicit hypothesis. -/
theorem chain_shape_complete {d : ℕ} [NeZero d] (hTal : TalagrandProductConcentrationInput)
    (k : Fin d) (s : Bool) (g : Space d → ℝ) (hg : IsConeChainShape (linfCone k s) g)
    (q : Space d) (hq : q ∈ interior (linfCone k s)) (hgq : 0 < g q)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n →
      IsPoissonPointProcess P (X n) (poissonIntensity (Set.univ : Set (Space d)) n))
    (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => P.real {ω | ε < |(n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone k s) (X n ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q|}) := by
  obtain ⟨T₀, hT₀, hdev⟩ := chain_unit_deviation hTal k s g hg q hq hgq ε hε
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hαpos : 0 < 1 / (d : ℝ) := div_pos one_pos hd
  have hcpos : 0 < ε ^ 2 / (16 * (2 * (g q + ε) + ε)) := by
    apply div_pos (by positivity)
    linarith
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ T₀ ≤ (N : ℝ) ^ (1 / (d : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop hαpos).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop T₀)
    exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩
  have hbase : Summable (fun n : ℕ => 4 * Real.exp
      (-(ε ^ 2 / (16 * (2 * (g q + ε) + ε))) * (n : ℝ) ^ (1 / (d : ℝ)))) :=
    (summable_exp_neg_mul_nat_rpow hcpos hαpos).mul_left 4
  have hshift : Summable (fun n : ℕ => P.real {ω | ε < |((n + N : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone k s) (X (n + N) ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q|}) := by
    refine Summable.of_nonneg_of_le (fun n => measureReal_nonneg) (fun n => ?_) hbase
    have hm1 : 1 ≤ n + N := by omega
    have hmN : n ≤ n + N := by omega
    obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((n + N : ℕ) : ℝ) ^ (1 / (d : ℝ)) := ⟨_, rfl⟩
    have hTpos : 0 < T := by
      rw [hTdef]
      exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n + N by omega)) _
    have hTne : T ≠ 0 := hTpos.ne'
    have hT0 : T₀ ≤ T := by
      rw [hTdef]
      exact le_trans hN (Real.rpow_le_rpow (Nat.cast_nonneg N)
        (by exact_mod_cast (show N ≤ n + N by omega)) hαpos.le)
    have hTd : T ^ d = ((n + N : ℕ) : ℝ) := by
      rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
        inv_mul_cancel₀ hd.ne', Real.rpow_one]
    have hYs := poisson_scale_to_unit hm1 (hX (n + N) hm1) T hTpos hTd
    have hev := hdev T hT0 Ω P (fun ω => (fun x : Space d => T • x) '' X (n + N) ω) hYs
    have hkey : P.real {ω | ε < |((n + N : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone k s) (X (n + N) ω ∩ coneInterval (linfCone k s) q)).toNat :
          ℝ) - g q|} =
        P.real {ω | ε * T < |((coneLongestChain (linfCone k s)
          ((fun x : Space d => T • x) '' X (n + N) ω ∩ coneInterval (linfCone k s) (T • q))).toNat :
          ℝ) - T * g q|} := by
      congr 1
      ext ω
      simp only [mem_setOf_eq]
      rw [coneLongestChain_smul_inter k s hTpos (X (n + N) ω) q, Real.rpow_neg (Nat.cast_nonneg _),
        ← hTdef]
      have e : T⁻¹ * ((coneLongestChain (linfCone k s)
          (X (n + N) ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) - g q =
          T⁻¹ * (((coneLongestChain (linfCone k s)
          (X (n + N) ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) - T * g q) := by
        field_simp
      rw [e]
      exact lt_abs_inv_mul_iff hTpos
    have hnT : ((n : ℝ)) ^ (1 / (d : ℝ)) ≤ T := by
      rw [hTdef]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmN) hαpos.le
    calc P.real {ω | ε < |((n + N : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone k s) (X (n + N) ω ∩ coneInterval (linfCone k s) q)).toNat :
            ℝ) - g q|}
        = P.real {ω | ε * T < |((coneLongestChain (linfCone k s)
          ((fun x : Space d => T • x) '' X (n + N) ω ∩ coneInterval (linfCone k s) (T • q))).toNat :
          ℝ) - T * g q|} := hkey
      _ ≤ 4 * Real.exp (-((ε ^ 2 / (16 * (2 * (g q + ε) + ε))) * T)) := hev
      _ ≤ 4 * Real.exp (-(ε ^ 2 / (16 * (2 * (g q + ε) + ε))) * (n : ℝ) ^ (1 / (d : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_left hnT hcpos.le
          linarith
  exact (summable_nat_add_iff (f := fun m : ℕ => P.real {ω | ε < |(m : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone k s) (X m ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) -
        g q|}) N).1 hshift

end ParetoPeeling.HigherDim
