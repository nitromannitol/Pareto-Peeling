import ParetoPeeling.Steps.Corrected.SharpnessP1Uniform

/-! # Rescaled height sandwiched between core and full chains -/

open Set

namespace ParetoPeeling

/-- A two-chain lower bound and the universal quadrant upper bounds imply
real-valued rescaled bounds, without a no-ties assumption on the cloud. -/
theorem sharpnessP1_rescaledHeight_chain_sandwich
    (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    {A B C : Set Plane} (hA : A.Finite) (hB : B ⊆ A) (hC : C ⊆ A)
    (x : Plane) (n : ℕ)
    (hlow : min (longestChain B) (longestChain C) ≤ height ψ A x) :
    min ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain B).toNat : ℝ))
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain C).toNat : ℝ)) ≤
      rescaledHeight ψ n A x ∧
    rescaledHeight ψ n A x ≤
      min ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (A ∩ Prop43Refutation.openLL x)).toNat : ℝ))
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (A ∩ Prop43Refutation.openUR x)).toNat : ℝ)) := by
  have hfinite : ∀ S : Set Plane, S ⊆ A → longestChain S ≠ ⊤ := by
    intro S hS
    have hle : longestChain S ≤ S.encard :=
      iSup_le fun _ => iSup_le fun hT => iSup_le fun _ => Set.encard_le_encard hT
    exact (hle.trans_lt (hA.subset hS).encard_lt_top).ne
  have hheight : height ψ A x ≠ ⊤ := height_ne_top hA x
  have hl : (min (longestChain B) (longestChain C)).toNat ≤ (height ψ A x).toNat :=
    ENat.toNat_le_toNat hlow hheight
  have hsw := (sharpness_height_le_southwest_chain ψ p hp hflat hA x).trans
    (sharpness_strict_chain_le_longestChain _)
  have hne := (sharpness_height_le_northeast_chain ψ p hp hflat hA x).trans
    (sharpness_strict_chain_le_longestChain _)
  have hsw' := ENat.toNat_le_toNat hsw (hfinite _ inter_subset_left)
  have hne' := ENat.toNat_le_toNat hne (hfinite _ inter_subset_left)
  have hs : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (hfinite B hB)
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (hfinite C hC)
  have hmin : min (longestChain B) (longestChain C) = (min b c : ℕ) := by
    rw [← hb, ← hc]
    rcases le_total b c with h | h
    · simp [min_eq_left h, (show (b : ℕ∞) ≤ c by exact_mod_cast h)]
    · simp [min_eq_right h, (show (c : ℕ∞) ≤ b by exact_mod_cast h)]
  rw [hmin] at hl
  rw [← hb, ← hc]
  simp only [ENat.toNat_coe] at hl ⊢
  simp only [rescaledHeight, heightReal, ← mul_min_of_nonneg _ _ hs]
  constructor <;> apply mul_le_mul_of_nonneg_left _ hs
  · exact_mod_cast hl
  · exact le_min (by exact_mod_cast hsw') (by exact_mod_cast hne')

end ParetoPeeling
