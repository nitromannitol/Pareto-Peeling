import ParetoPeeling.Steps.Corrected.ConstantConvexConcavity
import ParetoPeeling.Proofs.Sec1.Hamiltonian

/-! # Boundary continuity of the support envelope -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- At a zero of the envelope in the closure, the support-function formula
implies continuity relative to the closure. -/
theorem constantConvexEnvelope_continuousWithinAt_of_eq_zero
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) {U : Set Plane}
    (hUb : Bornology.IsBounded U) {c : ℝ} (hc : 0 < c)
    {x : Plane} (hz : constantConvexEnvelope φ U c x = 0) :
    ContinuousWithinAt (constantConvexEnvelope φ U c) (closure U) x := by
  obtain ⟨p₀, hp₀⟩ := φ.exists_effHamiltonian_pos hφ
  let F : Plane → Plane → ℝ := fun z p => Real.sqrt c *
    ((constantConvexSupport (closure U) p - ⟪p, z⟫_ℝ) / Real.sqrt (φ.effHamiltonian p))
  let S : Set ℝ := (fun p : Plane =>
    (constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) /
      Real.sqrt (φ.effHamiltonian p)) '' {p | 0 < φ.effHamiltonian p}
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hinf : sInf S = 0 := by
    have h : Real.sqrt c * sInf S = 0 := hz
    exact (mul_eq_zero.mp h).resolve_left hsqrt.ne'
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hpos : 0 < (ε / 2) / Real.sqrt c := div_pos (by linarith) hsqrt
  obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ :=
    exists_lt_of_csInf_lt (show S.Nonempty from ⟨_, p₀, hp₀, rfl⟩) (by rw [hinf]; exact hpos)
  have hp_lt' : F x p < ε / 2 := by
    dsimp [F]
    simpa [mul_comm] using (lt_div_iff₀ hsqrt).mp hp_lt
  have hcont : Continuous (fun z => F z p) := by
    dsimp [F]
    fun_prop
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyd
  have hclose := hδprop hyd
  rw [Real.dist_eq, abs_lt] at hclose
  have hupper : constantConvexEnvelope φ U c y ≤ F y p :=
    constantConvexEnvelope_le φ hUb c hy hp
  have hlower := constantConvexEnvelope_nonneg φ hUb c hy
  rw [Real.dist_eq, hz, sub_zero, abs_of_nonneg hlower]
  linarith [hclose.2]

/-- Zero boundary values and interior concavity imply continuity on the closure. -/
theorem constantConvexEnvelope_continuousOn_closure_of_boundary_zero
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) {U : Set Plane}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUconv : Convex ℝ U)
    {c : ℝ} (hc : 0 < c)
    (hzero : ∀ x ∈ frontier U, constantConvexEnvelope φ U c x = 0) :
    ContinuousOn (constantConvexEnvelope φ U c) (closure U) := by
  intro x hx
  by_cases hxU : x ∈ U
  · exact (((constantConvexEnvelope_continuousOn φ hφ hUo hUb hUconv c) x hxU).continuousAt
      (hUo.mem_nhds hxU)).continuousWithinAt
  · apply constantConvexEnvelope_continuousWithinAt_of_eq_zero φ hφ hUb hc
    apply hzero x
    rw [frontier, hUo.interior_eq]
    exact ⟨hx, hxU⟩

end ParetoPeeling
