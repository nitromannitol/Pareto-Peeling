import ParetoPeeling.Steps.Thm81.HullNecessity
import ParetoPeeling.Steps.Thm81.FinitePeeling
import ParetoPeeling.Proofs.Thm81.ComparisonDecrease

/-! The finite-witness property of the discrete ℓ∞ peeling height. -/

open Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- If all points of a witness cloud belong to a positive peel level, its
interior hull belongs to the same level. -/
theorem interior_hull_subset_interior_peel {d : ℕ}
    {A F : Set (Space d)} {k : ℕ}
    (hF : F ⊆ interior (peel linfNorm A (k + 1))) :
    interior (paretoHull linfNorm F) ⊆ interior (peel linfNorm A (k + 1)) := by
  intro x hx
  apply mem_interior_paretoHull_of_strict
  intro ks
  obtain ⟨z, hzF, hzx⟩ := strict_witness_of_mem_interior_paretoHull hx ks.1 ks.2
  have hz := hF hzF
  obtain ⟨a, ha, haz⟩ := strict_witness_of_mem_interior_paretoHull hz ks.1 ks.2
  refine ⟨a, ha, ?_⟩
  have hsum : (a - z) + (z - x) ∈ strictCone ks.1 ks.2 := by
    have := strictCone_add_linfCone (linfNorm_eq_signedCoord_of_strict haz).symm hzx
      (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
    simpa using this
  convert hsum using 1
  abel

/-- Finite ℓ∞ peeling heights satisfy the finite-witness selection property. -/
theorem heightReal_hasFiniteWitnessProperty {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) :
    HasFiniteWitnessProperty (heightReal linfNorm A) := by
  intro F hF x hx
  obtain ⟨z, hzF, hmin⟩ := F.exists_min_image (heightReal linfNorm A) hF
  refine ⟨z, hzF, ?_⟩
  by_contra hn
  have hlt : heightReal linfNorm A x < heightReal linfNorm A z := lt_of_not_ge hn
  let m := (height linfNorm A z).toNat
  have hm : 1 ≤ m := by
    have hx0 : 0 ≤ heightReal linfNorm A x := by
      simp [heightReal]
    have : (0 : ℝ) < (m : ℝ) := by
      change 0 < heightReal linfNorm A z
      linarith
    have : 0 < m := by exact_mod_cast this
    omega
  have hlevel : ∀ y ∈ F, y ∈ interior (peel linfNorm A m) := by
    intro y hy
    apply (mem_interior_peel_iff_le_height linfNorm A y hm).2
    have hreal : (m : ℝ) ≤ ((height linfNorm A y).toNat : ℝ) := hmin y hy
    have hnat : m ≤ (height linfNorm A y).toNat := by exact_mod_cast hreal
    have hcast : (m : ℕ∞) ≤ ((height linfNorm A y).toNat : ℕ∞) := by exact_mod_cast hnat
    simpa only [ENat.coe_toNat (height_linf_ne_top i hA y)] using hcast
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hxlevel := interior_hull_subset_interior_peel (by
    intro y hy
    simpa [hk, Nat.succ_eq_add_one] using hlevel y hy) hx
  have hxheight := (mem_interior_peel_iff_le_height linfNorm A x (by omega : 1 ≤ k + 1)).1 hxlevel
  have hnat : k + 1 ≤ (height linfNorm A x).toNat := by
    apply ENat.coe_le_coe.mp
    rw [ENat.coe_toNat (height_linf_ne_top i hA x)]
    exact hxheight
  have hreal : ((k + 1 : ℕ) : ℝ) ≤ heightReal linfNorm A x := by
    change ((k + 1 : ℕ) : ℝ) ≤ ((height linfNorm A x).toNat : ℝ)
    exact_mod_cast hnat
  change heightReal linfNorm A x < (m : ℝ) at hlt
  rw [hk] at hlt
  linarith

/-- Nonnegative rescaling preserves the discrete finite-witness property. -/
theorem rescaledHeight_hasFiniteWitnessProperty {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) (n : ℕ) :
    HasFiniteWitnessProperty (rescaledHeight linfNorm n A) := by
  intro F hF x hx
  obtain ⟨z, hz, hle⟩ := heightReal_hasFiniteWitnessProperty i hA F hF x hx
  refine ⟨z, hz, ?_⟩
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end ParetoPeeling.HigherDim
