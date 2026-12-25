import ParetoPeeling.Steps.Thm81.FacetSlabUniform
import ParetoPeeling.Steps.Thm81.FiniteFacetCover

/-! Local upper bounds at efficient-domain exterior points. -/

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Around each exterior point, any positive bound holds eventually and
uniformly on a sufficiently small ball, almost surely. -/
theorem poisson_exists_ae_eventually_local_small {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U) {x : Space d} (hx : x ∉ U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ y ∈ Metric.ball x r, rescaledHeight linfNorm n (X n ω) y ≤ ε := by
  classical
  obtain ⟨⟨k, s⟩, havoid⟩ := exists_linfCone_avoiding_open_efficient hU hEff hx
  have hother : ∃ j : Fin d, j ≠ k := by
    let j : Fin d := if k = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    refine ⟨j, ?_⟩
    dsimp [j]
    split_ifs with h <;> simp_all [Fin.ext_iff, eq_comm]
  let K : ℝ := ε / ((d : ℝ) * 2)
  have hden : 0 < (d : ℝ) * 2 := by positivity
  have hK : 0 < K := div_pos hε hden
  obtain ⟨r, hr, hchain⟩ := poisson_exists_ae_all_facetSlab_chainHeight_lt
    (by omega) k s x hU hbd X hX hK
  refine ⟨r, hr, ?_⟩
  filter_upwards [hchain, poisson_ae_all_finite_subset hU hbd X hX] with ω hc hf
  filter_upwards [hc, eventually_ge_atTop 1] with n hn hn1 y hy
  have hfin := (hf n hn1).1
  have hsup := (hf n hn1).2
  have hnorm : ‖y - x‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  let m := ⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊
  have hb : ∀ j : Fin d, j ≠ k → ∀ b : Bool,
      coneLongestChain (linfCone k s)
        {z | z ∈ X n ω ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
          coneFacet k j s b (z - x) < 0} ≤ (m : ℕ∞) := by
    intro j hj b
    exact le_of_lt (hn j hj b)
  have hh := height_toNat_le_facets_of_avoiding k s hother hfin x y hnorm
    (fun z hz => havoid z (hsup hz)) m hb
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hm : (m : ℝ) ≤ K * (n : ℝ) ^ (1 / (d : ℝ)) :=
    Nat.floor_le (mul_nonneg hK.le hL.le)
  have hheight : heightReal linfNorm (X n ω) y ≤
      ((d : ℝ) * 2) * (K * (n : ℝ) ^ (1 / (d : ℝ))) := by
    change ((height linfNorm (X n ω) y).toNat : ℝ) ≤ _
    have hc : ((height linfNorm (X n ω) y).toNat : ℝ) ≤ ((d : ℝ) * 2) * m := by
      exact_mod_cast hh
    exact hc.trans (mul_le_mul_of_nonneg_left hm hden.le)
  rw [rescaledHeight, Real.rpow_neg hnpos.le]
  calc
    _ ≤ ((n : ℝ) ^ (1 / (d : ℝ)))⁻¹ *
        (((d : ℝ) * 2) * (K * (n : ℝ) ^ (1 / (d : ℝ)))) :=
      mul_le_mul_of_nonneg_left hheight (inv_nonneg.mpr hL.le)
    _ = ε := by dsimp [K]; field_simp

end ParetoPeeling.HigherDim
