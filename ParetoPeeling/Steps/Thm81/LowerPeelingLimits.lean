import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed
import ParetoPeeling.Steps.Thm81.PeelingFiniteWitness

/-! Finite-witness and recovery estimates for lower peeling limits. -/

open Filter Set Topology Metric

namespace ParetoPeeling.HigherDim

/-- The finite lower half-relaxed limit of rescaled finite clouds has the
finite-witness property. -/
theorem lowerPeelingLimit_hasFiniteWitnessProperty {d : ℕ} (i : Fin d)
    (A : ℕ → Set (Space d)) (v : Space d → ℝ)
    (hA : ∀ᶠ n in atTop, (A n).Finite)
    (hv : ∀ x, (v x : EReal) = lowerHalfRelaxedLimit
      (fun n => rescaledHeight linfNorm n (A n)) x) :
    HasFiniteWitnessProperty v := by
  apply lowerHalfRelaxedLimit_hasFiniteWitnessProperty _ v hv
  filter_upwards [hA] with n hn
  exact rescaledHeight_hasFiniteWitnessProperty i hn n

/-- A continuous lower test is an eventual uniform lower bound, up to an
arbitrarily small error, on compact subsets of the contact region. -/
theorem eventually_uniform_lower_test {d : ℕ} {u : ℕ → Space d → ℝ}
    {v ψ : Space d → ℝ} {K : Set (Space d)} (hK : IsCompact K)
    (hv : ∀ x ∈ K, (v x : EReal) = lowerHalfRelaxedLimit u x)
    (hψ : Continuous ψ) (hcontact : ∀ x ∈ K, ψ x ≤ v x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, ψ y - ε < u n y := by
  have hs : ∀ x ∈ K, {p : ℕ × Space d | ψ p.2 - ε < u p.1 p.2} ∈
      (atTop : Filter ℕ) ×ˢ nhds x := by
    intro x hx
    have hlt : ((ψ x - ε / 2 : ℝ) : EReal) < lowerHalfRelaxedLimit u x := by
      rw [← hv x hx, EReal.coe_lt_coe_iff]
      have := hcontact x hx
      linarith
    obtain ⟨δ, hδ, hδlow⟩ := exists_lt_relaxedInf hlt
    have hψnear : ∀ᶠ y in nhds x, ψ y < ψ x + ε / 2 :=
      hψ.continuousAt.eventually_lt_const (by linarith)
    refine Filter.mem_of_superset (Filter.prod_mem_prod
      (ParetoPeeling.eventually_one_le_and_inv_le (half_pos hδ))
      (inter_mem (Metric.ball_mem_nhds x (half_pos hδ)) hψnear)) ?_
    rintro ⟨n, y⟩ ⟨⟨hn, hinv⟩, hyball, hyψ⟩
    have hy : ‖y - x‖ < δ / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hyball
    have hlow := hδlow.trans_le (relaxedInf_le_coe hn (by linarith : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ))
    have hlow' := EReal.coe_lt_coe_iff.mp hlow
    change ψ y < ψ x + ε / 2 at hyψ
    change ψ x - ε / 2 < u n y at hlow'
    change ψ y - ε < u n y
    linarith
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall hs)
  filter_upwards [ht₁] with n hn y hy
  exact hsub (show (n, y) ∈ t₁ ×ˢ t₂ from ⟨hn, subset_of_mem_nhdsSet ht₂ hy⟩)

end ParetoPeeling.HigherDim
