import ParetoPeeling.Steps.Corrected.SharpnessP1Uniform

/-! # Sampled supports from a high restricted-cloud height -/

open Set

namespace ParetoPeeling

/-- Enlarging a cloud can only increase its peeling height. -/
theorem sharpnessP1_height_mono_cloud (φ : PlanarNorm) {A B : Set Plane} (hAB : A ⊆ B)
    (x : Plane) : height φ A x ≤ height φ B x := by
  have hpeel : ∀ k : ℕ, peel φ A k ⊆ peel φ B k := by
    intro k
    induction k with
    | zero => simp [peel]
    | succ k ih =>
      rw [peel_succ, peel_succ]
      exact paretoHull_mono φ (inter_subset_inter hAB (interior_mono ih))
  apply Set.encard_le_encard
  intro k hk
  exact ⟨hk.1, interior_mono (hpeel k) hk.2⟩

/-- If a restricted cloud has height at least `k + 1` at a point, it
contains a sample of full-cloud height at least `k`. -/
theorem sharpnessP1_sample_of_restricted_height (ψ : PlanarNorm) (p : Plane)
    (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A S : Set Plane} (hA : A.Finite) (x : Plane) (k : ℕ)
    (hx : ((k + 1 : ℕ) : ℕ∞) ≤ height Lemma23Counterexample.ellOne (A ∩ S) x) :
    ∃ a ∈ A ∩ S, (k : ℕ∞) ≤ height ψ A a := by
  have hfin : (A ∩ S).Finite := hA.subset inter_subset_left
  obtain ⟨⟨a, ⟨ha, _⟩, hah⟩, _, _, _⟩ :=
    Prop43Refutation.exists_le_height_of_succ_le
      Prop43Refutation.prop43RefQuadrantHullStep_holds hfin hx
  refine ⟨a, ha, hah.trans ?_⟩
  exact (sharpnessP1_height_mono_cloud _ inter_subset_left a).trans
    (sharpness_adapted_height_le ψ p hp hflat hfacet A hA a)

/-- High restricted-cloud heights in the two walls supply the sampled wall
points needed for the local chain identity. -/
theorem sharpnessP1_wall_samples_of_restricted_heights (ψ : PlanarNorm) (p : Plane)
    (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (D : ℝ) (xUL xLR : Plane) (k : ℕ)
    (hUL : ((k + 1 : ℕ) : ℕ∞) ≤
      height Lemma23Counterexample.ellOne (A ∩ sharpnessWallPlus D) xUL)
    (hLR : ((k + 1 : ℕ) : ℕ∞) ≤
      height Lemma23Counterexample.ellOne (A ∩ sharpnessWallMinus D) xLR) :
    (∃ a ∈ A ∩ sharpnessWallPlus D, (k : ℕ∞) ≤ height ψ A a) ∧
    (∃ a ∈ A ∩ sharpnessWallMinus D, (k : ℕ∞) ≤ height ψ A a) := by
  exact ⟨sharpnessP1_sample_of_restricted_height ψ p hp hflat hfacet hA xUL k hUL,
    sharpnessP1_sample_of_restricted_height ψ p hp hflat hfacet hA xLR k hLR⟩

/-- Wall-restricted height bounds exceeding a common core-chain bound imply
the exact local height identity throughout the coordinate square. -/
theorem sharpnessP1_local_identity_of_restricted_wall_heights
    (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D)
    {A : Set Plane} (hA : A.Finite)
    (hsub : A ⊆ sharpnessOrderHull (sharpnessSource R D))
    (hNT : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (xUL xLR : Plane) (k : ℕ)
    (hcore : longestChain (A ∩ sharpnessCore R) ≤ (k : ℕ∞))
    (hUL : ((k + 1 : ℕ) : ℕ∞) ≤
      height Lemma23Counterexample.ellOne (A ∩ sharpnessWallPlus D) xUL)
    (hLR : ((k + 1 : ℕ) : ℕ∞) ≤
      height Lemma23Counterexample.ellOne (A ∩ sharpnessWallMinus D) xLR) :
    ∀ x : Plane, |x 0| < 1 / 3 → |x 1| < 1 / 3 →
      height ψ A x = min
        (longestChain (A ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1}))
        (longestChain (A ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R})) := by
  obtain ⟨⟨bUL, hbUL, hhUL⟩, ⟨bLR, hbLR, hhLR⟩⟩ :=
    sharpnessP1_wall_samples_of_restricted_heights ψ p hp hflat hfacet hA D xUL xLR k hUL hLR
  intro x hx0 hx1
  exact sharpnessP1_local_height_identity_of_core ψ p hp hflat hfacet hR hD hA hsub hNT
    bUL bLR hbUL hbLR (hcore.trans hhUL) (hcore.trans hhLR) x hx0 hx1

end ParetoPeeling
