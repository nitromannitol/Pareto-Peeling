import ParetoPeeling.Steps.Corrected.SharpnessP1Wall

/-! # A strict wall-height gap implies the local identity -/

open Set Filter

namespace ParetoPeeling

/-- A positive rescaling preserves a strict gap between a finite core chain
and a finite wall height, yielding the integer bound required for a support. -/
theorem sharpnessP1_succ_chain_le_height_of_scaled_gap
    {R : ℝ} {A S : Set Plane} (hA : A.Finite) (x : Plane) {c : ℝ} (hc : 0 < c)
    (hgap : c * ((longestChain (A ∩ sharpnessCore R)).toNat : ℝ) <
      c * heightReal Lemma23Counterexample.ellOne (A ∩ S) x) :
    (((longestChain (A ∩ sharpnessCore R)).toNat + 1 : ℕ) : ℕ∞) ≤
      height Lemma23Counterexample.ellOne (A ∩ S) x := by
  have hreal := lt_of_mul_lt_mul_left hgap (le_of_lt hc)
  change ((longestChain (A ∩ sharpnessCore R)).toNat : ℝ) <
    ((height Lemma23Counterexample.ellOne (A ∩ S) x).toNat : ℝ) at hreal
  have hnat : (longestChain (A ∩ sharpnessCore R)).toNat + 1 ≤
      (height Lemma23Counterexample.ellOne (A ∩ S) x).toNat := by
    exact Nat.succ_le_of_lt (by exact_mod_cast hreal)
  rw [← ENat.coe_toNat (height_ne_top (hA.subset inter_subset_left) x)]
  exact_mod_cast hnat

/-- Strict rescaled wall-height gaps imply the local finite-cloud identity. -/
theorem sharpnessP1_local_identity_of_scaled_wall_gap
    (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D)
    {A : Set Plane} (hA : A.Finite)
    (hsub : A ⊆ sharpnessOrderHull (sharpnessSource R D))
    (hNT : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (xUL xLR : Plane) {c : ℝ} (hc : 0 < c)
    (hUL : c * ((longestChain (A ∩ sharpnessCore R)).toNat : ℝ) <
      c * heightReal Lemma23Counterexample.ellOne (A ∩ sharpnessWallPlus D) xUL)
    (hLR : c * ((longestChain (A ∩ sharpnessCore R)).toNat : ℝ) <
      c * heightReal Lemma23Counterexample.ellOne (A ∩ sharpnessWallMinus D) xLR) :
    ∀ x : Plane, |x 0| < 1 / 3 → |x 1| < 1 / 3 →
      height ψ A x = min
        (longestChain (A ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1}))
        (longestChain (A ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R})) := by
  have hchain : longestChain (A ∩ sharpnessCore R) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (hA.subset inter_subset_left).encard_lt_top.ne
    exact iSup_le fun _ => iSup_le fun hS => iSup_le fun _ => Set.encard_le_encard hS
  apply sharpnessP1_local_identity_of_restricted_wall_heights ψ p hp hflat hfacet hR hD
    hA hsub hNT xUL xLR (longestChain (A ∩ sharpnessCore R)).toNat
  · exact (ENat.coe_toNat hchain).ge
  · exact sharpnessP1_succ_chain_le_height_of_scaled_gap hA xUL hc hUL
  · exact sharpnessP1_succ_chain_le_height_of_scaled_gap hA xLR hc hLR

end ParetoPeeling
