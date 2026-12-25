import ParetoPeeling.Steps.Thm81.PeelLevels

/-! Monotonicity and shifted lower bounds for higher-dimensional peeling. -/

open Set

namespace ParetoPeeling.HigherDim

/-- A cloud contained in a peel layer generates subsequent layers inside the
corresponding shifted layers of the original cloud. -/
theorem peel_subset_shifted {d : ℕ} (φ : Space d → ℝ)
    {A B : Set (Space d)} {k : ℕ} (hB : B ⊆ A ∩ interior (peel φ A k)) :
    ∀ m : ℕ, 1 ≤ m → peel φ B m ⊆ peel φ A (k + m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simpa [peel] using (paretoHull_mono φ hB)
    | succ m =>
      have hi := ih (by omega)
      simpa only [peel, Nat.add_succ] using
        (paretoHull_mono φ (Set.inter_subset_inter (hB.trans inter_subset_left)
          (interior_mono hi)))

/-- Inclusion of point sets preserves all peeling layers. -/
theorem peel_mono_cloud {d : ℕ} (φ : Space d → ℝ)
    {A B : Set (Space d)} (hAB : A ⊆ B) :
    ∀ k, peel φ A k ⊆ peel φ B k := by
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    exact paretoHull_mono φ (Set.inter_subset_inter hAB (interior_mono ih))

/-- A positive finite height in a cloud contained in the kth layer adds at
least k to the height in the original cloud. -/
theorem heightReal_ge_add_of_subset_peel {d : ℕ} (φ : Space d → ℝ)
    {A B : Set (Space d)} {k : ℕ} {x : Space d}
    (hB : B ⊆ A ∩ interior (peel φ A k))
    (hAfin : height φ A x ≠ ⊤) (hBfin : height φ B x ≠ ⊤)
    (hpos : 0 < heightReal φ B x) :
    (k : ℝ) + heightReal φ B x ≤ heightReal φ A x := by
  let m := (height φ B x).toNat
  have hm : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := hpos
    exact_mod_cast (show (1 : ℕ) ≤ m by exact Nat.one_le_iff_ne_zero.mpr (by
      intro hz; simp [hz] at this))
  have hmem : x ∈ interior (peel φ B m) :=
    (mem_interior_peel_iff_le_height φ B x hm).2 (by
      rw [ENat.coe_toNat hBfin])
  have hmem' : x ∈ interior (peel φ A (k + m)) :=
    interior_mono (peel_subset_shifted φ hB m hm) hmem
  have hle := (mem_interior_peel_iff_le_height φ A x (by omega : 1 ≤ k + m)).1 hmem'
  have hnat : k + m ≤ (height φ A x).toNat := by
    apply ENat.coe_le_coe.mp
    rw [ENat.coe_toNat hAfin]
    exact hle
  change (k : ℝ) + (m : ℝ) ≤ ((height φ A x).toNat : ℝ)
  exact_mod_cast hnat

end ParetoPeeling.HigherDim
