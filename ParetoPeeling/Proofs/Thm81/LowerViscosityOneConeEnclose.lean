import ParetoPeeling.Proofs.Thm81.ConeGapCover

/-! # The one-active-cone lower test (A1): inner enclosures of moving cone intervals

For a query `x` near `x0`, the sampled chains in the moving interval `x + δe + I_{Q0}` (with
`I_Q = coneInterval K Q`) can be counted from below by a fixed rational interval `b + I_Q`, provided
`b` and `Q` are chosen with margins. This is the inner enclosure used for the lower bound on the
chain length. The enclosure is purely deterministic. -/

open Set Filter Topology
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- Inner enclosure of a moving cone interval by a fixed cone interval with margins. -/
theorem oneCone_enclose_subset {K : Set (Space d)}
    (hKs : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K)
    (hKa : ∀ q ∈ K, ∀ q' ∈ K, q + q' ∈ K)
    {e : Space d} {ρ : ℝ} (hball : Metric.ball e ρ ⊆ K) {μ : ℝ} (hμ : 0 < μ)
    {δ : ℝ} {x0 x b Q Q0 : Space d}
    (hb : ‖b - x0 - (δ + μ) • e‖ < μ * ρ / 2) (hx : ‖x0 - x‖ < μ * ρ / 2)
    (hQ : Q0 - Q - (2 * μ) • e ∈ K) :
    {w | w - b ∈ coneInterval K Q} ⊆ {w | w - (x + δ • e) ∈ coneInterval K Q0} := by
  intro w hw
  obtain ⟨hvK, hQv⟩ := hw
  set σ : Space d := (b - x0 - (δ + μ) • e) + (x0 - x) with hσ
  have hσn : ‖σ‖ < μ * ρ := by
    calc ‖σ‖ ≤ ‖b - x0 - (δ + μ) • e‖ + ‖x0 - x‖ := norm_add_le _ _
      _ < μ * ρ / 2 + μ * ρ / 2 := add_lt_add hb hx
      _ = μ * ρ := by ring
  have hu : w - (x + δ • e) = (w - b) + (μ • e + σ) := by
    rw [hσ]
    module
  have hμσ : μ • e + σ ∈ K := coneGap_smul_add_mem hKs hball hμ hσn
  have hμσ' : μ • e + (-σ) ∈ K := coneGap_smul_add_mem hKs hball hμ (by rwa [norm_neg])
  refine ⟨?_, ?_⟩
  · show w - (x + δ • e) ∈ K
    rw [hu]
    exact hKa _ hvK _ hμσ
  · show Q0 - (w - (x + δ • e)) ∈ K
    have e2 : Q0 - (w - (x + δ • e)) =
        (Q - (w - b)) + ((Q0 - Q - (2 * μ) • e) + (μ • e + (-σ))) := by
      rw [hu, hσ]
      module
    rw [e2]
    exact hKa _ hQv _ (hKa _ hQ _ hμσ')

/-- A rational (dense) point of the interior, with the margin needed for the inner enclosure and
with its value close to a prescribed point. -/
theorem oneCone_dense_pick {K : Set (Space d)} {D : Set (Space d)} (hD : Dense D)
    {e Q0 : Space d} {μ τ : ℝ} (hτ : 0 < τ) (hμe : μ • e ∈ interior K)
    (hQ' : Q0 - (3 * μ) • e ∈ interior K) :
    ∃ Q ∈ D, Q ∈ interior K ∧ Q0 - (2 * μ) • e - Q ∈ interior K ∧
      dist Q (Q0 - (3 * μ) • e) < τ := by
  set Q' : Space d := Q0 - (3 * μ) • e with hQ'def
  have hopen : IsOpen ({Q : Space d | Q ∈ interior K} ∩
      {Q : Space d | Q0 - (2 * μ) • e - Q ∈ interior K} ∩ Metric.ball Q' τ) := by
    refine IsOpen.inter (IsOpen.inter isOpen_interior ?_) Metric.isOpen_ball
    exact isOpen_interior.preimage (continuous_const.sub continuous_id)
  have hne : ({Q : Space d | Q ∈ interior K} ∩
      {Q : Space d | Q0 - (2 * μ) • e - Q ∈ interior K} ∩ Metric.ball Q' τ).Nonempty := by
    refine ⟨Q', ⟨⟨hQ', ?_⟩, Metric.mem_ball_self hτ⟩⟩
    have hrw : Q0 - (2 * μ) • e - Q' = μ • e := by
      rw [hQ'def]
      module
    show Q0 - (2 * μ) • e - Q' ∈ interior K
    rw [hrw]
    exact hμe
  obtain ⟨Q, hQD, hQW⟩ := hD.exists_mem_open hopen hne
  exact ⟨Q, hQD, hQW.1.1, hQW.1.2, Metric.mem_ball.1 hQW.2⟩

end ParetoPeeling.HigherDim
