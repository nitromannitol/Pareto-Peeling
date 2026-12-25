import ParetoPeeling.Steps.Corrected.GeneralCorollariesGradient
import ParetoPeeling.Defs.Viscosity

/-! # Viscosity contacts under homeomorphisms -/
open Set Filter
open scoped Topology
namespace ParetoPeeling

/-- A homeomorphism transfers an upper contact to its image. -/
theorem TouchesFromAbove.comp_homeomorph_symm (T : Plane ≃ₜ Plane)
    {ψ w : Plane → ℝ} {x : Plane} (h : TouchesFromAbove ψ (w ∘ T) x) :
    TouchesFromAbove (ψ ∘ T.symm) w (T x) := by
  obtain ⟨r, hr, hle, heq⟩ := h
  have hs : T.symm ⁻¹' Metric.ball x r ∈ 𝓝 (T x) :=
    T.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds x hr)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ / 2, by positivity, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ Metric.ball (T x) δ := by
      rw [Metric.mem_ball, Metric.mem_closedBall] at *
      linarith
    have hm := hδs hy'
    have hb : T.symm y ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hm
    simpa using hle (T.symm y) hb
  · simpa using heq

/-- A homeomorphism transfers a lower contact to its image. -/
theorem TouchesFromBelow.comp_homeomorph_symm (T : Plane ≃ₜ Plane)
    {ψ w : Plane → ℝ} {x : Plane} (h : TouchesFromBelow ψ (w ∘ T) x) :
    TouchesFromBelow (ψ ∘ T.symm) w (T x) := by
  obtain ⟨r, hr, hle, heq⟩ := h
  have hs : T.symm ⁻¹' Metric.ball x r ∈ 𝓝 (T x) :=
    T.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds x hr)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ / 2, by positivity, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ Metric.ball (T x) δ := by
      rw [Metric.mem_ball, Metric.mem_closedBall] at *
      linarith
    have hm := hδs hy'
    have hb : T.symm y ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hm
    simpa using hle (T.symm y) hb
  · simpa using heq

end ParetoPeeling
