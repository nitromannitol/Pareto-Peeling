import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothCore

/-! # Decomposition of longest chains -/

open Set

namespace ParetoPeeling

/-- The longest-chain functional is subadditive under unions. -/
theorem sharpnessP1_longestChain_union_le (A B : Set Plane) :
    longestChain (A ∪ B) ≤ longestChain A + longestChain B := by
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hchain => ?_
  have hcover : C ⊆ (C ∩ A) ∪ (C ∩ B) := by
    intro x hx
    rcases hC hx with ha | hb
    · exact Or.inl ⟨hx, ha⟩
    · exact Or.inr ⟨hx, hb⟩
  have hA : (C ∩ A).encard ≤ longestChain A :=
    le_iSup_of_le (C ∩ A) (le_iSup_of_le inter_subset_right
      (le_iSup_of_le (hchain.mono inter_subset_left) le_rfl))
  have hB : (C ∩ B).encard ≤ longestChain B :=
    le_iSup_of_le (C ∩ B) (le_iSup_of_le inter_subset_right
      (le_iSup_of_le (hchain.mono inter_subset_left) le_rfl))
  exact (encard_le_encard hcover).trans ((encard_union_le _ _).trans (add_le_add hA hB))

/-- A chain in a cloud can be bounded by its portions in two covering sets. -/
theorem sharpnessP1_longestChain_le_of_cover (X S A B : Set Plane)
    (hcover : S ⊆ A ∪ B) :
    longestChain (X ∩ S) ≤ longestChain (X ∩ A) + longestChain (X ∩ B) := by
  calc
    longestChain (X ∩ S) ≤ longestChain ((X ∩ A) ∪ (X ∩ B)) :=
      longestChain_mono (by
        rintro x ⟨hx, hs⟩
        rcases hcover hs with ha | hb
        · exact Or.inl ⟨hx, ha⟩
        · exact Or.inr ⟨hx, hb⟩)
    _ ≤ _ := sharpnessP1_longestChain_union_le _ _

/-- For a finite cloud, the scaled chain count inherits the subadditive
bound from any two-set cover. -/
theorem sharpnessP1_scaled_chain_le_of_cover (X S A B : Set Plane) (hX : X.Finite)
    (hcover : S ⊆ A ∪ B) (t : ℝ) (ht : 0 ≤ t) :
    t * ((longestChain (X ∩ S)).toNat : ℝ) ≤
      t * ((longestChain (X ∩ A)).toNat : ℝ) +
        t * ((longestChain (X ∩ B)).toNat : ℝ) := by
  have hfinite : ∀ T : Set Plane, longestChain (X ∩ T) ≠ ⊤ := by
    intro T
    have hle : longestChain (X ∩ T) ≤ (X ∩ T).encard :=
      iSup_le fun _ => iSup_le fun hC => iSup_le fun _ => encard_le_encard hC
    exact (hle.trans_lt ((hX.subset inter_subset_left).encard_lt_top)).ne
  have hAB : longestChain (X ∩ A) + longestChain (X ∩ B) ≠ ⊤ := by
    simp [hfinite A, hfinite B]
  have hnat := ENat.toNat_le_toNat (sharpnessP1_longestChain_le_of_cover X S A B hcover) hAB
  rw [ENat.toNat_add (hfinite A) (hfinite B)] at hnat
  have hreal : ((longestChain (X ∩ S)).toNat : ℝ) ≤
      ((longestChain (X ∩ A)).toNat : ℝ) + ((longestChain (X ∩ B)).toNat : ℝ) := by
    exact_mod_cast hnat
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hreal ht

end ParetoPeeling
