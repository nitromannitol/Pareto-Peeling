import ParetoPeeling.Steps.Thm81.RootScaleShell
import ParetoPeeling.Steps.Thm81.PrismShellContainment
import ParetoPeeling.Steps.Thm81.RescaledPrismAnnular

/-! Concrete root-scale annular shells. -/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Root-scale shells satisfy the geometric and intensity hypotheses inside a
coordinate box when their limiting annulus fits strictly inside the box. -/
theorem eventually_rootScale_prism_shell_geometry {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {U : Set (Space d)} (a : Space d) {R q A B H E : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hH : 8 * E < H) (hinner : 8 * q < A * H)
    (houter : 2 * (A + B) * H < R)
    (hmean : Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
      |LinearMap.det (prismLinear i j δ)| * (2 * E) ^ d)
    (hU : ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U) :
    ∀ᶠ n : ℕ in atTop,
      let L := (n : ℝ) ^ (1 / (d : ℝ))
      let r := ⌊A * L⌋₊
      let m := ⌊B * L⌋₊
      0 < H / L ∧ 0 ≤ E / L ∧ 8 * (E / L) < H / L ∧ E / L ≤ q ∧
      8 * q < ((r : ℝ) + 1) * (H / L) ∧
      (∀ ℓ < m, ∀ t b s z, z ∈ physicalPrismCell i j δ (H / L) (E / L) (r + ℓ) t b s → a + z ∈ U) ∧
      Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * (E / L)) ^ d) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd'
  have hL : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => E / ((n : ℝ) ^ (1 / (d : ℝ)))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hL)
  have hgap : 0 < R - 2 * (A + B) * H := by linarith
  filter_upwards [eventually_ge_atTop 1, he.eventually (gt_mem_nhds hq),
    he.eventually (gt_mem_nhds (show 0 < (R - 2 * (A + B) * H) / 3 by linarith))] with n hn heq her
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
  change 0 < H / L ∧ 0 ≤ E / L ∧ 8 * (E / L) < H / L ∧ E / L ≤ q ∧
    8 * q < ((⌊A * L⌋₊ : ℝ) + 1) * (H / L) ∧
    (∀ ℓ < ⌊B * L⌋₊, ∀ t b s z, z ∈ physicalPrismCell i j δ (H / L) (E / L) (⌊A * L⌋₊ + ℓ) t b s → a + z ∈ U) ∧
    Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * (E / L)) ^ d)
  refine ⟨div_pos hH0 hL0, div_nonneg hE hL0.le, ?_, le_of_lt heq, ?_, ?_, ?_⟩
  · simpa [mul_div_assoc] using (div_lt_div_iff_of_pos_right hL0).2 hH
  · nlinarith
  · intro ℓ hℓ t b s z hz
    apply physicalPrismCell_translated_subset_of_outer_radius i j hji a hδ hδ1
      (div_nonneg hH0.le hL0.le) (div_nonneg hE hL0.le) hU hℓ _ t b s hz
    nlinarith
  · change Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
      (n : ℝ) * (|LinearMap.det (prismLinear i j δ)| *
        (2 * (E / (n : ℝ) ^ (1 / (d : ℝ)))) ^ d)
    calc
      _ ≤ |LinearMap.det (prismLinear i j δ)| * (2 * E) ^ d := hmean
      _ = |LinearMap.det (prismLinear i j δ)| *
          ((n : ℝ) * (2 * (E / (n : ℝ) ^ (1 / (d : ℝ)))) ^ d) := by
            rw [rootScale_cell_mean hd hn0 E]
      _ = _ := by ring


end ParetoPeeling.HigherDim
