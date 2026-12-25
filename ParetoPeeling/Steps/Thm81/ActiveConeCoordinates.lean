import ParetoPeeling.Steps.Thm81.ActiveConeOpposite
import ParetoPeeling.Proofs.Thm81.ComparisonHull

/-! Coordinate bounds for active signed cones. -/

open Set
open scoped InnerProductSpace BigOperators

namespace ParetoPeeling.HigherDim

/-- An active cone bounds the sum of the other coordinate magnitudes. -/
theorem active_cone_coordinate_sum_le {d : ℕ} (k : Fin d) (s : Bool)
    (p : Space d) (hactive : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) :
    signedCoord k s p + ∑ i ∈ Finset.univ.erase k, |p i| ≤ 0 := by
  let sv : Fin d → ℝ := fun i => if i = k then boolSgn s else if 0 ≤ p i then 1 else -1
  have hsvk : sv k = boolSgn s := by simp [sv]
  have hsvabs : ∀ i, |sv i| = 1 := by
    intro i
    simp only [sv]
    split_ifs
    · exact boolSgn_abs s
    · simp
    · simp
  let w : Space d := WithLp.toLp 2 sv
  have hw : ∀ i, w i = sv i := fun i => by simp [w]
  have hnorm : linfNorm w = 1 := by
    apply le_antisymm
    · apply linfNorm_le_of_abs_le zero_le_one
      intro i
      rw [hw, hsvabs]
    · have h := abs_coord_le_linfNorm w k
      rwa [hw, hsvk, boolSgn_abs] at h
  have hcone : w ∈ linfCone k s := by
    show signedCoord k s w = linfNorm w
    rw [signedCoord_eq_boolSgn, hw, hsvk, boolSgn_mul_self, hnorm]
  have hinner : ⟪p, w⟫_ℝ = ∑ i, p i * sv i := by
    simp [PiLp.inner_apply, hw, mul_comm]
  have hterm : ∀ i ∈ Finset.univ.erase k, p i * sv i = |p i| := by
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.1 hi).1
    simp only [sv, if_neg hik]
    exact mul_sign_eq_abs (p i)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => p i * sv i) (Finset.mem_univ k)
  have hsum : (∑ i ∈ Finset.univ.erase k, p i * sv i) =
      ∑ i ∈ Finset.univ.erase k, |p i| := Finset.sum_congr rfl hterm
  have hh := hactive w hcone
  rw [hinner, ← hsplit, hsum] at hh
  rw [signedCoord_eq_boolSgn, hsvk] at *
  nlinarith

end ParetoPeeling.HigherDim
