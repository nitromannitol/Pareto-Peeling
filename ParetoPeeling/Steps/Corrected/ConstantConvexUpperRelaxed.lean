import ParetoPeeling.Steps.Corrected.ConstantConvexRealBound
import ParetoPeeling.Steps.Corrected.ConstantConvexDiagonal

/-! # Upper half-relaxed limit of constant-density peeling -/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace ParetoPeeling

universe u

/-- A product-neighborhood bound controls the upper half-relaxed limit. -/
theorem upperHalfRelaxedLimit_le_of_eventually_prod {u : ℕ → Plane → ℝ} {x : Plane} {b : ℝ}
    (h : ∀ᶠ q : ℕ × Plane in atTop ×ˢ 𝓝 x, u q.1 q.2 ≤ b) :
    upperHalfRelaxedLimit u x ≤ (b : EReal) := by
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.1 h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hS
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  have hδ : 0 < min (r / 2) ((N : ℝ) + 1)⁻¹ := lt_min (half_pos hr) (by positivity)
  refine (upperHalfRelaxedLimit_le_relaxedSup hδ).trans (iSup₂_le fun n hn => iSup₂_le fun y hy => ?_)
  have hi : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
    have := min_le_right (r / 2) ((N : ℝ) + 1)⁻¹
    have := norm_nonneg (y - x)
    linarith
  have hnN : N + 1 ≤ n := succ_le_of_inv_le hn hi
  have hyT : y ∈ T := hrT (by
    rw [Metric.mem_ball, dist_eq_norm]
    have := min_le_left (r / 2) ((N : ℝ) + 1)⁻¹
    have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
    linarith)
  have hp : (n, y) ∈ S ×ˢ T := ⟨hN n (by omega), hyT⟩
  exact EReal.coe_le_coe_iff.2 (hST hp)

/-- The Barles-Perthame upper half-relaxed limit is almost surely bounded by
the constant-density support envelope throughout the domain closure. -/
theorem ae_constant_upperHalfRelaxedLimit_le_envelope (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (c : ℝ) (hc : 0 < c) (hconst : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ x ∈ closure U,
      upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x ≤
        (constantConvexEnvelope φ U c x : EReal) := by
  filter_upwards [ae_constant_convergent_rescaledHeight_bound hI φ hφ U f hU hUb hf c hc hconst Ω P X hX]
    with ω hω
  intro x hx
  by_contra hnot
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_of_not_ge hnot)
  have hb : constantConvexEnvelope φ U c x < b := EReal.coe_lt_coe_iff.1 hb1
  have he : ∀ᶠ q : ℕ × Plane in atTop ×ˢ 𝓝 x, rescaledHeight φ q.1 (X q.1 ω) q.2 < b := by
    apply eventually_prod_of_convergent_sequences (u := fun n z => rescaledHeight φ n (X n ω) z)
    intro y hy
    have h := hω x hx y hy (b - constantConvexEnvelope φ U c x) (by linarith)
    simpa using h
  have hu := upperHalfRelaxedLimit_le_of_eventually_prod
    (u := fun n z => rescaledHeight φ n (X n ω) z) (he.mono fun _ h => h.le)
  exact (not_lt_of_ge hu) hb2

end ParetoPeeling
