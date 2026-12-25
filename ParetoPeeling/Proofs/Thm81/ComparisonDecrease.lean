import ParetoPeeling.Proofs.Thm81.ComparisonHull

/-! # Decrease lemma for the Theorem 8.1 comparison

If a finite-witness function `b` has two-sided quadratic bounds with gradient `G` at `y`, and
`G` is strictly negative on a signed cone `K \ {0}`, then `b (y + q) < b y` for every
`q ∈ K \ {0}` (the decrease lemma). The proof places the
finite-witness set at `y + q` and `y + ε v_L` (`v_L` in the other strict cones, from
`exists_strict_witness_of_neg`) and tests the witness property at `y + τ q - τ² e`. -/

open Filter Set
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

theorem smul_mem_strictCone {d : ℕ} {k : Fin d} {s : Bool} {v : Space d}
    (hv : v ∈ strictCone k s) {c : ℝ} (hc : 0 < c) : c • v ∈ strictCone k s := by
  obtain ⟨h0, hj⟩ := hv
  have hsc : signedCoord k s (c • v) = c * signedCoord k s v := by
    unfold signedCoord
    split_ifs <;> simp only [PiLp.smul_apply, smul_eq_mul, mul_neg]
  refine ⟨by rw [hsc]; exact mul_pos hc h0, fun j hj' => ?_⟩
  rw [hsc]
  have hlt := hj j hj'
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
  exact mul_lt_mul_of_pos_left hlt hc

theorem strictCone_add_linfCone {d : ℕ} {kk : Fin d} {ss : Bool} {q e : Space d}
    (hq : signedCoord kk ss q = linfNorm q) (he : e ∈ strictCone kk ss) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    a • q + b • e ∈ strictCone kk ss := by
  obtain ⟨he0, hej⟩ := he
  have hadd : signedCoord kk ss (a • q + b • e) =
      a * signedCoord kk ss q + b * signedCoord kk ss e := by
    unfold signedCoord
    split_ifs <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_neg, neg_add]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hadd]
    have h1 : 0 ≤ a * signedCoord kk ss q := mul_nonneg ha (by rw [hq]; exact norm_nonneg _)
    nlinarith
  · rw [hadd]
    have hqj : |q j| ≤ signedCoord kk ss q := by
      rw [hq]; exact abs_coord_le_linfNorm q j
    have hej' := hej j hj
    have hstep : |(a • q + b • e) j| ≤ a * |q j| + b * |e j| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * q j + b * e j| ≤ |a * q j| + |b * e j| := abs_add_le _ _
        _ = a * |q j| + b * |e j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos hb]
    have hmul1 : a * |q j| ≤ a * signedCoord kk ss q := mul_le_mul_of_nonneg_left hqj ha
    have hmul2 : b * |e j| < b * signedCoord kk ss e := mul_lt_mul_of_pos_left hej' hb
    linarith

theorem single_mem_strictCone {d : ℕ} (kk : Fin d) (ss : Bool) :
    (EuclideanSpace.single kk (boolSgn ss) : Space d) ∈ strictCone kk ss := by
  have hkk : (EuclideanSpace.single kk (boolSgn ss) : Space d) kk = boolSgn ss := by simp
  refine ⟨?_, fun j hj => ?_⟩
  · rw [signedCoord_eq_boolSgn, hkk, boolSgn_mul_self]
    norm_num
  · have hjj : (EuclideanSpace.single kk (boolSgn ss) : Space d) j = 0 := by simp [hj]
    rw [signedCoord_eq_boolSgn, hkk, boolSgn_mul_self, hjj, abs_zero]
    norm_num

/-- The decrease lemma: two-sided quadratic bounds at `y` with gradient `G`, strict negativity
of `G` on `K \ {0}`, and the finite-witness property give `b (y + q) < b y` on `K \ {0}`. -/
theorem decrease_of_finiteWitness {d : ℕ} {b : Space d → ℝ} (hb : HasFiniteWitnessProperty b)
    {y G : Space d} {C : ℝ} (hC : 0 ≤ C)
    (hup : ∀ h : Space d, b (y + h) ≤ b y + ⟪G, h⟫_ℝ + C * ‖h‖ ^ 2)
    (hlow : ∀ h : Space d, b y + ⟪G, h⟫_ℝ - C * ‖h‖ ^ 2 ≤ b (y + h))
    {kk : Fin d} {ss : Bool} (hneg : ∀ q ∈ linfCone kk ss, q ≠ 0 → ⟪G, q⟫_ℝ < 0)
    {q : Space d} (hq : q ∈ linfCone kk ss) (hq0 : q ≠ 0) :
    b (y + q) < b y := by
  by_contra hcon
  have hcon' : b y ≤ b (y + q) := not_lt.1 hcon
  have hqc : signedCoord kk ss q = linfNorm q := hq
  obtain ⟨e, hedef⟩ : ∃ e : Space d, e = EuclideanSpace.single kk (boolSgn ss) := ⟨_, rfl⟩
  have he : e ∈ strictCone kk ss := by rw [hedef]; exact single_mem_strictCone kk ss
  choose! v hvs hvG using fun ks (hks : ks ≠ (kk, ss)) => exists_strict_witness_of_neg hneg ks hks
  -- a small step ε for the witnesses `y + ε v_L`
  have hεev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ks : Fin d × Bool, ks ≠ (kk, ss) →
      0 ≤ ε * ⟪G, v ks⟫_ℝ - C * ε ^ 2 * ‖v ks‖ ^ 2 := by
    rw [Filter.eventually_all]
    intro ks
    by_cases hks : ks = (kk, ss)
    · exact Filter.Eventually.of_forall fun ε h => absurd hks h
    · have hA := hvG ks hks
      have hN1 : 0 < C * ‖v ks‖ ^ 2 + 1 := by
        have := mul_nonneg hC (sq_nonneg ‖v ks‖)
        linarith
      have hr : 0 < ⟪G, v ks⟫_ℝ / (C * ‖v ks‖ ^ 2 + 1) := div_pos hA hN1
      filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
      intro _
      have hεpos : 0 < ε := hε.1
      have hε1 : ε * (C * ‖v ks‖ ^ 2 + 1) < ⟪G, v ks⟫_ℝ := by
        have hε2 := hε.2
        rwa [lt_div_iff₀ hN1] at hε2
      have hAN : ε * (C * ‖v ks‖ ^ 2) < ⟪G, v ks⟫_ℝ := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hAN hεpos
      have hsq : C * ε ^ 2 * ‖v ks‖ ^ 2 = ε * (ε * (C * ‖v ks‖ ^ 2)) := by ring
      rw [hsq]
      linarith
  obtain ⟨ε, hεok, hεpos⟩ : ∃ ε : ℝ, (∀ ks : Fin d × Bool, ks ≠ (kk, ss) →
      0 ≤ ε * ⟪G, v ks⟫_ℝ - C * ε ^ 2 * ‖v ks‖ ^ 2) ∧ 0 < ε :=
    (hεev.and eventually_mem_nhdsWithin).exists
  -- the interior point `y + τ q - τ² e`, with the other witnesses still strict
  have hmemev : ∀ ks : Fin d × Bool, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ks ≠ (kk, ss) → ε • v ks - τ • q + τ ^ 2 • e ∈ strictCone ks.1 ks.2 := by
    intro ks
    by_cases hks : ks = (kk, ss)
    · exact Filter.Eventually.of_forall fun τ h => absurd hks h
    · have hcont : Continuous fun τ : ℝ => ε • v ks - τ • q + τ ^ 2 • e := by fun_prop
      have hmem0 : ε • v ks ∈ strictCone ks.1 ks.2 := smul_mem_strictCone (hvs ks hks) hεpos
      have hf0 : (fun τ : ℝ => ε • v ks - τ • q + τ ^ 2 • e) 0 ∈ strictCone ks.1 ks.2 := by
        simpa using hmem0
      have hev := hcont.continuousAt.eventually_mem ((strictCone_isOpen ks.1 ks.2).mem_nhds hf0)
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with τ hτ
      intro _
      exact hτ
  -- constants in the explicit bound
  have hqneg : ⟪G, q⟫_ℝ < 0 := hneg q hq hq0
  obtain ⟨a', ha'def⟩ : ∃ a' : ℝ, a' = -⟪G, q⟫_ℝ := ⟨_, rfl⟩
  have ha'pos : 0 < a' := by rw [ha'def]; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = |⟪G, e⟫_ℝ| + C * (‖q‖ + ‖e‖) ^ 2 := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by
    rw [hMdef]
    exact add_nonneg (abs_nonneg _) (mul_nonneg hC (sq_nonneg _))
  have hτall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (0 < τ ∧ τ < 1 ∧ τ * (M + 1) < a') ∧
      ∀ ks : Fin d × Bool, ks ≠ (kk, ss) → ε • v ks - τ • q + τ ^ 2 • e ∈ strictCone ks.1 ks.2 := by
    have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < 1 := Ioo_mem_nhdsGT zero_lt_one
    have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * (M + 1) < a' := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos ha'pos (by linarith : (0 : ℝ) < M + 1))] with τ hτ
      have hτ2 := hτ.2
      rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < M + 1)] at hτ2
    have h3 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ks : Fin d × Bool, ks ≠ (kk, ss) →
        ε • v ks - τ • q + τ ^ 2 • e ∈ strictCone ks.1 ks.2 :=
      Filter.eventually_all.2 hmemev
    filter_upwards [h1, h2, h3] with τ hτ1 hτ2 hτ3
    exact ⟨⟨hτ1.1, hτ1.2, hτ2⟩, hτ3⟩
  obtain ⟨τ, ⟨⟨hτ0, hτ1, hτM⟩, hτmem⟩⟩ := hτall.exists
  -- the quadratic bound makes `b (y + τ q - τ² e) < b y`
  have hdown : b (y + (τ • q - τ ^ 2 • e)) < b y := by
    set h : Space d := τ • q - τ ^ 2 • e with hh
    have hinner : ⟪G, h⟫_ℝ = τ * ⟪G, q⟫_ℝ - τ ^ 2 * ⟪G, e⟫_ℝ := by
      rw [hh, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hnorm_le : ‖h‖ ≤ τ * (‖q‖ + ‖e‖) := by
      rw [hh]
      have h1 : ‖τ • q‖ = τ * ‖q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
      have h2 : ‖τ ^ 2 • e‖ = τ ^ 2 * ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
      have h3 : τ ^ 2 * ‖e‖ ≤ τ * ‖e‖ := by
        have : τ ^ 2 ≤ τ := by nlinarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      calc ‖τ • q - τ ^ 2 • e‖ ≤ ‖τ • q‖ + ‖τ ^ 2 • e‖ := norm_sub_le _ _
        _ = τ * ‖q‖ + τ ^ 2 * ‖e‖ := by rw [h1, h2]
        _ ≤ τ * ‖q‖ + τ * ‖e‖ := by linarith
        _ = τ * (‖q‖ + ‖e‖) := by ring
    have hsq : ‖h‖ ^ 2 ≤ (τ * (‖q‖ + ‖e‖)) ^ 2 := by
      have := norm_nonneg h
      nlinarith
    have hCsq : C * ‖h‖ ^ 2 ≤ τ ^ 2 * (C * (‖q‖ + ‖e‖) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsq hC
      nlinarith
    have hup_h := hup h
    rw [hinner] at hup_h
    have hneg_e : -(τ ^ 2 * ⟪G, e⟫_ℝ) ≤ τ ^ 2 * |⟪G, e⟫_ℝ| := by
      have := neg_le_abs ⟪G, e⟫_ℝ
      nlinarith [sq_nonneg τ]
    have hqa : τ * ⟪G, q⟫_ℝ = -(τ * a') := by rw [ha'def]; ring
    have hτMa : τ * M < a' := by nlinarith
    have hτ2M : τ ^ 2 * M < τ * a' := by nlinarith
    have hfinal : τ ^ 2 * M = τ ^ 2 * (|⟪G, e⟫_ℝ| + C * (‖q‖ + ‖e‖) ^ 2) := by
      rw [hMdef]
    nlinarith
  -- the finite witness family
  let w : Fin d × Bool → Space d := fun ks => if ks = (kk, ss) then y + q else y + ε • v ks
  let F : Finset (Space d) := Finset.univ.image w
  have hwF : ∀ ks, w ks ∈ F := fun ks => Finset.mem_image_of_mem w (Finset.mem_univ ks)
  have hyτ : y + (τ • q - τ ^ 2 • e) ∈ interior (paretoHull linfNorm (F : Set (Space d))) := by
    apply mem_interior_paretoHull_of_strict
    intro ks
    by_cases hks : ks = (kk, ss)
    · refine ⟨w ks, Finset.mem_coe.2 (hwF ks), ?_⟩
      have hwks : w ks = y + q := by simp [w, hks]
      rw [hwks]
      have hvec : y + q - (y + (τ • q - τ ^ 2 • e)) = (1 - τ) • q + τ ^ 2 • e := by
        module
      rw [hvec]
      subst hks
      exact strictCone_add_linfCone hqc he (by linarith) (by positivity)
    · refine ⟨w ks, Finset.mem_coe.2 (hwF ks), ?_⟩
      have hwks : w ks = y + ε • v ks := by simp [w, hks]
      rw [hwks]
      have hvec : y + ε • v ks - (y + (τ • q - τ ^ 2 • e)) =
          ε • v ks - τ • q + τ ^ 2 • e := by
        module
      rw [hvec]
      exact hτmem ks hks
  obtain ⟨z, hzF, hbz⟩ := hb F ⟨w (kk, ss), hwF _⟩ _ hyτ
  obtain ⟨ks, -, hzks⟩ := Finset.mem_image.1 hzF
  by_cases hks : ks = (kk, ss)
  · have hz : z = y + q := by rw [← hzks]; simp [w, hks]
    rw [hz] at hbz
    linarith
  · have hz : z = y + ε • v ks := by rw [← hzks]; simp [w, hks]
    rw [hz] at hbz
    have hlo := hlow (ε • v ks)
    have hinner' : ⟪G, ε • v ks⟫_ℝ = ε * ⟪G, v ks⟫_ℝ := real_inner_smul_right _ _ _
    have hnorm : ‖ε • v ks‖ ^ 2 = ε ^ 2 * ‖v ks‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεpos, mul_pow]
    rw [hinner', hnorm] at hlo
    have hcheck := hεok ks hks
    have hCC : C * (ε ^ 2 * ‖v ks‖ ^ 2) = C * ε ^ 2 * ‖v ks‖ ^ 2 := by ring
    rw [hCC] at hlo
    linarith

end ParetoPeeling.HigherDim
