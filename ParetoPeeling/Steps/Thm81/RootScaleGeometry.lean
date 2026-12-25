import ParetoPeeling.Steps.Thm81.RootScaleShell

/-! Concrete root-scale annular shells. -/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Root-scale shells satisfy the geometric and intensity hypotheses inside a
coordinate box when their limiting annulus fits strictly inside the box. -/
theorem eventually_rootScale_shell_geometry {d : ℕ} (i : Fin d)
    {U : Set (Space d)} (a : Space d) {R q A B H E : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hH : 4 * E < H) (hinner : 4 * q < A * H)
    (houter : (A + B) * H < R)
    (hmean : Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (2 * E) ^ d)
    (hU : ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U) :
    ∀ᶠ n : ℕ in atTop,
      let L := (n : ℝ) ^ (1 / (d : ℝ))
      let r := ⌊A * L⌋₊
      let m := ⌊B * L⌋₊
      0 < H / L ∧ 0 ≤ E / L ∧ 4 * (E / L) < H / L ∧ E / L ≤ q ∧
      4 * q < ((r : ℝ) + 1) * (H / L) ∧
      (∀ ℓ < m, ∀ j s z, z ∈ isotropicShellCell (H / L) (E / L) (r + ℓ) j s → a + z ∈ U) ∧
      Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (2 * (E / L)) ^ d := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd'
  have hL : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => E / ((n : ℝ) ^ (1 / (d : ℝ)))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hL)
  have hgap : 0 < R - (A + B) * H := by linarith
  filter_upwards [eventually_ge_atTop 1, he.eventually (gt_mem_nhds hq),
    he.eventually (gt_mem_nhds hgap)] with n hn heq her
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  let L : ℝ := (n : ℝ) ^ (1 / (d : ℝ))
  have hL0 : 0 < L := Real.rpow_pos_of_pos hn' _
  have hH0 : 0 < H := by linarith
  have hr := Nat.lt_floor_add_one (A * L)
  have hr' := Nat.floor_le (mul_nonneg hA hL0.le)
  have hm' := Nat.floor_le (mul_nonneg hB hL0.le)
  have hin : A * H < ((⌊A * L⌋₊ : ℕ) : ℝ) * (H / L) + H / L := by
    have hm := mul_lt_mul_of_pos_right hr (div_pos hH0 hL0)
    have heq : A * L * (H / L) = A * H := by field_simp
    rw [heq] at hm
    nlinarith
  have hout : (((⌊A * L⌋₊ + ⌊B * L⌋₊ : ℕ) : ℝ) * (H / L)) ≤ (A + B) * H := by
    have hm := mul_le_mul_of_nonneg_right (add_le_add hr' hm') (div_nonneg hH0.le hL0.le)
    have heq : (A * L + B * L) * (H / L) = (A + B) * H := by field_simp
    simpa only [Nat.cast_add, heq] using hm
  dsimp only
  change 0 < H / L ∧ 0 ≤ E / L ∧ 4 * (E / L) < H / L ∧ E / L ≤ q ∧
    4 * q < ((⌊A * L⌋₊ : ℝ) + 1) * (H / L) ∧
    (∀ ℓ < ⌊B * L⌋₊, ∀ j s z, z ∈ isotropicShellCell (H / L) (E / L) (⌊A * L⌋₊ + ℓ) j s → a + z ∈ U) ∧
    Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (2 * (E / L)) ^ d
  refine ⟨div_pos hH0 hL0, div_nonneg hE hL0.le, ?_, le_of_lt heq, ?_, ?_, ?_⟩
  · simpa [mul_div_assoc] using (div_lt_div_iff_of_pos_right hL0).2 hH
  · nlinarith
  · intro ℓ hℓ j s z hz
    apply isotropicShellCell_translated_subset_of_outer_radius a (div_nonneg hH0.le hL0.le) hU hℓ _ j s hz
    linarith
  · change Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤
      (n : ℝ) * (2 * (E / (n : ℝ) ^ (1 / (d : ℝ)))) ^ d
    rw [rootScale_cell_mean hd hn0 E]
    exact hmean

/-- Root-scale annuli give a uniform positive lower bound for rescaled heights
in the central query box, almost surely for all sufficiently large indices. -/
theorem poisson_ae_eventually_rootScale_lower {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (a : Space d)
    {R q A B H E : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 < B) (hE : 0 ≤ E)
    (hH : 4 * E < H) (hinner : 4 * q < A * H)
    (houter : (A + B) * H < R)
    (hmean : Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (2 * E) ^ d)
    (hU : ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ j, |(x - a) j| ≤ q) →
        B / 8 ≤ rescaledHeight linfNorm n (Y n ω) x := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have h := poisson_ae_eventually_rescaled_annular_lower i Y U
    (fun n => ⌊A * (n : ℝ) ^ (1 / (d : ℝ))⌋₊)
    (fun n => ⌊B * (n : ℝ) ^ (1 / (d : ℝ))⌋₊) a q
    (fun n => H / (n : ℝ) ^ (1 / (d : ℝ)))
    (fun n => E / (n : ℝ) ^ (1 / (d : ℝ))) (half_pos hB) hY
    (eventually_rootScale_shell_geometry i a hq hA hB.le hE hH hinner houter hmean hU)
    (eventually_floor_power_ge hB (one_div_pos.mpr hd))
  filter_upwards [h] with ω hω
  filter_upwards [hω] with n hn hf x hx
  have hh := hn hf x hx
  linarith

/-- Every coordinate box contained in the domain has a smaller central box
on which the rescaled heights have an almost-sure positive eventual bound. -/
theorem poisson_ae_eventually_positive_on_box {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (a : Space d)
    {R : ℝ} (hR : 0 < R)
    (hU : ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∃ q c : ℝ, 0 < q ∧ 0 < c ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
        ∀ x : Space d, (∀ j, |(x - a) j| ≤ q) →
          c ≤ rescaledHeight linfNorm n (Y n ω) x := by
  let E : ℝ := max 1 (Real.log (2 * ((d * 2 : ℕ) : ℝ)))
  let H : ℝ := 4 * E + 1
  let A : ℝ := R / (4 * H)
  have hE : 1 ≤ E := le_max_left _ _
  have hlog : Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ E := le_max_right _ _
  have hH : 0 < H := by dsimp [H]; linarith
  have hA : 0 < A := div_pos hR (by positivity)
  have hAH : A * H = R / 4 := by dsimp [A]; field_simp
  have hpow : 2 * E ≤ (2 * E) ^ d :=
    le_self_pow₀ (by linarith) (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  refine ⟨R / 32, A / 8, by positivity, by positivity, ?_⟩
  apply poisson_ae_eventually_rootScale_lower i Y a (R := R) (A := A) (B := A)
    (H := H) (E := E) (by positivity) hA.le hA (by linarith)
    (by dsimp [H]; linarith) (by rw [hAH]; linarith) ?_ ?_ hU hY
  · nlinarith [hAH]
  · linarith

/-- In a bounded open domain, finite Poisson clouds give the positive
central-box bound without an additional finiteness condition. -/
theorem poisson_ae_eventually_positive_on_box_of_bounded {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (a : Space d)
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U) {R : ℝ} (hR : 0 < R)
    (hU : ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U)
    (hY : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∃ q c : ℝ, 0 < q ∧ 0 < c ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        ∀ x : Space d, (∀ j, |(x - a) j| ≤ q) →
          c ≤ rescaledHeight linfNorm n (Y n ω) x := by
  have hYe : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hY n hn
  obtain ⟨q, c, hq, hc, he⟩ := poisson_ae_eventually_positive_on_box i Y a hR hU hYe
  refine ⟨q, c, hq, hc, ?_⟩
  filter_upwards [he, poisson_ae_all_finite_subset hopen hbounded Y hY] with ω heω hfω
  filter_upwards [heω, eventually_ge_atTop 1] with n hn hn1
  exact hn (hfω n hn1).1

end ParetoPeeling.HigherDim
