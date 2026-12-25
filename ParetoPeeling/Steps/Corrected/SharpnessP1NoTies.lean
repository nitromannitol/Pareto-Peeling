import ParetoPeeling.Steps.Corrected.SharpnessP1Chains
import ParetoPeeling.Proofs.Sec3.LongestChain
import ParetoPeeling.Steps.Corrected.SharpnessDomain

/-! # Strict and weak chains for diffuse Poisson clouds -/

open Set Filter MeasureTheory

namespace ParetoPeeling

/-- For a set without coordinate ties, weak northeast chains and strict
northeast chains have the same longest-chain length. -/
theorem sharpnessP1_strict_chain_eq_longestChain {A : Set Plane}
    (hA : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y) :
    strictNortheastLongestChain A = longestChain A := by
  apply le_antisymm (sharpness_strict_chain_le_longestChain A)
  unfold longestChain strictNortheastLongestChain
  refine iSup_le fun C => iSup_le fun hCA => iSup_le fun hchain => ?_
  have hs : IsStrictNortheastChain C := by
    intro x hx y hy hne
    have h0 : x 0 ≠ y 0 := fun he => hne (hA x (hCA hx) y (hCA hy) (Or.inl he))
    have h1 : x 1 ≠ y 1 := fun he => hne (hA x (hCA hx) y (hCA hy) (Or.inr he))
    rcases hchain hx hy hne with h | h
    · exact Or.inl ⟨lt_of_le_of_ne h.1 h0, lt_of_le_of_ne h.2 h1⟩
    · exact Or.inr ⟨lt_of_le_of_ne h.1 h0.symm, lt_of_le_of_ne h.2 h1.symm⟩
  exact le_iSup_of_le C (le_iSup_of_le hCA (le_iSup_of_le hs le_rfl))

/-- A Poisson process with locally bounded density almost surely has the
same strict and weak longest-chain lengths in every subset of the cloud. -/
theorem sharpnessP1_poisson_chain_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → Set Plane) (μ : Measure Plane)
    (hY : IsPoissonPointProcess P Y μ)
    (hμ : ∀ K : Set Plane, IsCompact K → ∃ C : ℝ, ∀ A : Set Plane,
      MeasurableSet A → A ⊆ K → μ A ≤ ENNReal.ofReal C * volume A) :
    ∀ᵐ ω ∂P, ∀ S : Set Plane, S ⊆ Y ω →
      strictNortheastLongestChain S = longestChain S := by
  filter_upwards [prop31NoTiesStep_holds Ω P Y μ hY hμ] with ω hω
  intro S hS
  apply sharpnessP1_strict_chain_eq_longestChain
  exact fun x hx y hy h => hω x (hS hx) y (hS hy) h

/-- If both sampled supports reach the smaller quadrant chain length, the
finite-cloud peeling height is exactly that smaller length. -/
theorem sharpnessP1_height_eq_min_chain (ψ : PlanarNorm) (p : Plane)
    (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (x bUL bLR : Plane)
    (hbUL : bUL ∈ A) (hbLR : bLR ∈ A)
    (hUL : ∀ z ∈ A ∩ (Prop43Refutation.openLL x ∪ Prop43Refutation.openUR x),
      bUL ∈ Prop43Refutation.openUL z)
    (hLR : ∀ z ∈ A ∩ (Prop43Refutation.openLL x ∪ Prop43Refutation.openUR x),
      bLR ∈ Prop43Refutation.openLR z)
    (hxUL : bUL ∈ Prop43Refutation.openUL x)
    (hxLR : bLR ∈ Prop43Refutation.openLR x)
    (hULh : min (strictNortheastLongestChain (A ∩ Prop43Refutation.openLL x))
        (strictNortheastLongestChain (A ∩ Prop43Refutation.openUR x)) ≤ height ψ A bUL)
    (hLRh : min (strictNortheastLongestChain (A ∩ Prop43Refutation.openLL x))
        (strictNortheastLongestChain (A ∩ Prop43Refutation.openUR x)) ≤ height ψ A bLR) :
    height ψ A x = min (strictNortheastLongestChain (A ∩ Prop43Refutation.openLL x))
        (strictNortheastLongestChain (A ∩ Prop43Refutation.openUR x)) := by
  apply le_antisymm
  · exact le_min (sharpness_height_le_southwest_chain ψ p hp hflat hA x)
      (sharpness_height_le_northeast_chain ψ p hp hflat hA x)
  · have h := sharpnessP1_chain_length_min_le_height ψ p hp hflat hfacet hA x bUL bLR
      hbUL hbLR hUL hLR hxUL hxLR
    rw [min_eq_left (le_min hULh hLRh)] at h
    exact h

/-- The exact two-chain height identity in the ordinary componentwise order,
for a cloud without coordinate ties. -/
theorem sharpnessP1_height_eq_min_longestChain (ψ : PlanarNorm) (p : Plane)
    (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite)
    (hNT : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (x bUL bLR : Plane) (hbUL : bUL ∈ A) (hbLR : bLR ∈ A)
    (hUL : ∀ z ∈ A ∩ (Prop43Refutation.openLL x ∪ Prop43Refutation.openUR x),
      bUL ∈ Prop43Refutation.openUL z)
    (hLR : ∀ z ∈ A ∩ (Prop43Refutation.openLL x ∪ Prop43Refutation.openUR x),
      bLR ∈ Prop43Refutation.openLR z)
    (hxUL : bUL ∈ Prop43Refutation.openUL x)
    (hxLR : bLR ∈ Prop43Refutation.openLR x)
    (hULh : min (longestChain (A ∩ Prop43Refutation.openLL x))
        (longestChain (A ∩ Prop43Refutation.openUR x)) ≤ height ψ A bUL)
    (hLRh : min (longestChain (A ∩ Prop43Refutation.openLL x))
        (longestChain (A ∩ Prop43Refutation.openUR x)) ≤ height ψ A bLR) :
    height ψ A x = min (longestChain (A ∩ Prop43Refutation.openLL x))
        (longestChain (A ∩ Prop43Refutation.openUR x)) := by
  have hsw := sharpnessP1_strict_chain_eq_longestChain (A := A ∩ Prop43Refutation.openLL x)
    (fun a ha b hb h => hNT a ha.1 b hb.1 h)
  have hne := sharpnessP1_strict_chain_eq_longestChain (A := A ∩ Prop43Refutation.openUR x)
    (fun a ha b hb h => hNT a ha.1 b hb.1 h)
  have h := sharpnessP1_height_eq_min_chain ψ p hp hflat hfacet hA x bUL bLR hbUL hbLR
    hUL hLR hxUL hxLR (by simpa only [hsw, hne] using hULh)
    (by simpa only [hsw, hne] using hLRh)
  simpa only [hsw, hne] using h

/-- The two distant walls are northwest and southeast of every local
quadrant point, as well as of the query itself. -/
theorem sharpnessP1_wall_support_geometry {R D : ℝ} (hR : 2 < R)
    (hD : 8 * (R + 1) < D) {x bUL bLR : Plane}
    (hx0 : |x 0| < 1 / 3) (hx1 : |x 1| < 1 / 3)
    (hbUL : bUL ∈ sharpnessWallPlus D) (hbLR : bLR ∈ sharpnessWallMinus D) :
    bUL ∈ Prop43Refutation.openUL x ∧ bLR ∈ Prop43Refutation.openLR x ∧
    ∀ z ∈ sharpnessOrderHull (sharpnessSource R D) ∩
        (Prop43Refutation.openLL x ∪ Prop43Refutation.openUR x),
      bUL ∈ Prop43Refutation.openUL z ∧ bLR ∈ Prop43Refutation.openLR z := by
  have hx0' := abs_lt.mp hx0
  have hx1' := abs_lt.mp hx1
  rcases hbUL with ⟨hu0, hu1, hu2, hu3⟩
  rcases hbLR with ⟨hl0, hl1, hl2, hl3⟩
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  intro z hz
  have hbounds : -R < z 0 ∧ z 0 < 1 ∧ -1 < z 1 ∧ z 1 < R := by
    rcases hz.2 with hsw | hne
    · have h := (sharpnessOrderHull_local_sw hR hD hx0 hx1).1 ⟨hz.1, hsw⟩
      exact ⟨h.1, by linarith [h.2.1], h.2.2.1, by linarith [h.2.2.2]⟩
    · have h := (sharpnessOrderHull_local_ne hR hD hx0 hx1).1 ⟨hz.1, hne⟩
      exact ⟨by linarith [h.1], h.2.1, by linarith [h.2.2.1], h.2.2.2⟩
  exact ⟨⟨by linarith [hbounds.1], by linarith [hbounds.2.2.2]⟩,
    ⟨by linarith [hbounds.2.1], by linarith [hbounds.2.2.1]⟩⟩

/-- In the local square, the cloud sections in the two flat cones are the
explicit southwest and northeast rectangles of the constant-density example. -/
theorem sharpnessP1_local_cloud_sections {R D : ℝ} (hR : 2 < R)
    (hD : 8 * (R + 1) < D) {A : Set Plane}
    (hA : A ⊆ sharpnessOrderHull (sharpnessSource R D)) {x : Plane}
    (hx0 : |x 0| < 1 / 3) (hx1 : |x 1| < 1 / 3) :
    A ∩ Prop43Refutation.openLL x =
      A ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1} ∧
    A ∩ Prop43Refutation.openUR x =
      A ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R} := by
  constructor <;> ext z <;> simp only [mem_inter_iff, mem_setOf_eq]
  · constructor
    · rintro ⟨hz, hq⟩
      exact ⟨hz, (sharpnessOrderHull_local_sw hR hD hx0 hx1).1 ⟨hA hz, hq⟩⟩
    · rintro ⟨hz, h⟩
      exact ⟨hz, h.2.1, h.2.2.2⟩
  · constructor
    · rintro ⟨hz, hq⟩
      exact ⟨hz, (sharpnessOrderHull_local_ne hR hD hx0 hx1).1 ⟨hA hz, hq⟩⟩
    · rintro ⟨hz, h⟩
      exact ⟨hz, h.1, h.2.2.1⟩

/-- The finite-cloud identity for the local height, given sampled wall supports of sufficient
height, simultaneously applies at any query in the local coordinate square. -/
theorem sharpnessP1_local_height_identity (ψ : PlanarNorm) (p : Plane)
    (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D)
    {A : Set Plane} (hA : A.Finite)
    (hsub : A ⊆ sharpnessOrderHull (sharpnessSource R D))
    (hNT : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (x bUL bLR : Plane) (hx0 : |x 0| < 1 / 3) (hx1 : |x 1| < 1 / 3)
    (hbUL : bUL ∈ A ∩ sharpnessWallPlus D) (hbLR : bLR ∈ A ∩ sharpnessWallMinus D)
    (hULh : min (longestChain (A ∩ Prop43Refutation.openLL x))
        (longestChain (A ∩ Prop43Refutation.openUR x)) ≤ height ψ A bUL)
    (hLRh : min (longestChain (A ∩ Prop43Refutation.openLL x))
        (longestChain (A ∩ Prop43Refutation.openUR x)) ≤ height ψ A bLR) :
    height ψ A x = min
      (longestChain (A ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1}))
      (longestChain (A ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R})) := by
  obtain ⟨hxUL, hxLR, hs⟩ := sharpnessP1_wall_support_geometry hR hD hx0 hx1 hbUL.2 hbLR.2
  have h := sharpnessP1_height_eq_min_longestChain ψ p hp hflat hfacet hA hNT x bUL bLR
    hbUL.1 hbLR.1 (fun z hz => (hs z ⟨hsub hz.1, hz.2⟩).1)
    (fun z hz => (hs z ⟨hsub hz.1, hz.2⟩).2) hxUL hxLR hULh hLRh
  obtain ⟨hsw, hne⟩ := sharpnessP1_local_cloud_sections hR hD hsub hx0 hx1
  simpa only [hsw, hne] using h

end ParetoPeeling
