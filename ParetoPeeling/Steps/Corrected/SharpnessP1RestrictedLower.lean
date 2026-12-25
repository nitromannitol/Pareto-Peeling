import ParetoPeeling.Steps.Corrected.SharpnessP1WallGap
import ParetoPeeling.Steps.Corrected.SharpnessP1WallInterior

/-! # Lower bounds from a restricted order-hull cloud -/

open Set

namespace ParetoPeeling

/-- When the restriction to the order hull has the wall gap, its local
identity gives a lower bound for the full cloud, even if the latter has
points outside the order hull. -/
theorem sharpnessP1_full_height_lower_of_restricted_gap
    (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D)
    {A : Set Plane} (hA : A.Finite)
    (hNT : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (xUL xLR : Plane) {c : ℝ} (hc : 0 < c)
    (hUL : c * ((longestChain ((A ∩ sharpnessOrderHull (sharpnessSource R D)) ∩ sharpnessCore R)).toNat : ℝ) <
      c * heightReal Lemma23Counterexample.ellOne
        ((A ∩ sharpnessOrderHull (sharpnessSource R D)) ∩ sharpnessWallPlus D) xUL)
    (hLR : c * ((longestChain ((A ∩ sharpnessOrderHull (sharpnessSource R D)) ∩ sharpnessCore R)).toNat : ℝ) <
      c * heightReal Lemma23Counterexample.ellOne
        ((A ∩ sharpnessOrderHull (sharpnessSource R D)) ∩ sharpnessWallMinus D) xLR) :
    ∀ x : Plane, |x 0| < 1 / 3 → |x 1| < 1 / 3 →
      min (longestChain (A ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1}))
        (longestChain (A ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R})) ≤
      height ψ A x := by
  let H := sharpnessOrderHull (sharpnessSource R D)
  let B := A ∩ H
  have hB : B.Finite := hA.subset inter_subset_left
  have hBNT : ∀ x ∈ B, ∀ y ∈ B, (x 0 = y 0 ∨ x 1 = y 1) → x = y :=
    fun x hx y hy h => hNT x hx.1 y hy.1 h
  have hid := sharpnessP1_local_identity_of_scaled_wall_gap ψ p hp hflat hfacet hR hD
    hB (show B ⊆ H from inter_subset_right) hBNT xUL xLR hc hUL hLR
  intro x hx0 hx1
  have hs : {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1} ⊆ H := by
    intro z hz
    have hx0' := abs_lt.mp hx0
    have hx1' := abs_lt.mp hx1
    apply sharpnessCore_in_orderHull
    exact ⟨hz.1, by linarith [hz.2.1], hz.2.2.1, by linarith [hz.2.2.2]⟩
  have ht : {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R} ⊆ H := by
    intro z hz
    have hx0' := abs_lt.mp hx0
    have hx1' := abs_lt.mp hx1
    apply sharpnessCore_in_orderHull
    exact ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩
  have hs' : B ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1} =
      A ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1} := by
    simp only [B, inter_assoc, inter_eq_right.mpr hs]
  have ht' : B ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R} =
      A ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R} := by
    simp only [B, inter_assoc, inter_eq_right.mpr ht]
  have h := hid x hx0 hx1
  rw [hs', ht'] at h
  rw [← h]
  exact sharpnessP1_height_mono_cloud ψ inter_subset_left x

end ParetoPeeling
