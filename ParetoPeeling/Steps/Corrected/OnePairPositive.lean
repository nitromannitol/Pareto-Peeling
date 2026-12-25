import ParetoPeeling.Steps.Corrected.OnePairRecovery
import ParetoPeeling.Steps.Corrected.OnePairSelection

/-! # Positivity at a positive-slope upper test -/

open Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The same-cloud remote exclusion forces the contact value to be positive,
since rescaled peeling heights are nonnegative everywhere. -/
theorem onePair_positive_contact {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : ℕ → Set Plane} (hfin : ∀ n, (A n).Finite) {ψ : Plane → ℝ} {x₀ : Plane}
    (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (A n)) x₀)
    (hv : 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ)
    (hw : 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ) : 0 < ψ x₀ := by
  have hcopy := htouch
  obtain ⟨_, _, _, hm⟩ := hcopy
  obtain ⟨k, y, hk, hy, hrec⟩ := onePair_exists_recovery hm.symm
  obtain ⟨r, hr, δ, hδ, hremote⟩ :=
    onePair_recovery_localization hp hpair hfin hψ htouch hv hw hk hy hrec
  obtain ⟨j, hj⟩ := hremote.exists
  obtain ⟨hw1, _, _⟩ := isExtremalPair_flatCone hp
  let z := y j - r • φ.flatW p
  have hzq : y j - z ∈ φ.flatCone p := by
    have heq : y j - z = r • φ.flatW p := by dsimp [z]; abel
    rw [heq]
    exact (smul_flatW_mem_flatCone hp hr).1
  have hzr : r ≤ ‖z - y j‖ := by
    rw [norm_sub_rev, show y j - z = r • φ.flatW p by dsimp [z]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw1, mul_one]
  have ht := hj z hzq hzr
  have hnonneg : 0 ≤ rescaledHeight φ (k j) (A (k j)) z :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  linarith

end ParetoPeeling
