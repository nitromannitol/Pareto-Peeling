import ParetoPeeling.Statements.Thm11General
import ParetoPeeling.Steps.Sec7.Lemma77
import ParetoPeeling.Steps.Sec2.Prop21
import ParetoPeeling.Proofs.Sec2.Durier

/-! # Finite-witness property of finite-cloud heights -/

open Set

namespace ParetoPeeling

/-- A finite-cloud height satisfies the global finite-witness inequality. -/
theorem heightReal_hasFiniteWitnessProperty (φ : PlanarNorm) {A : Set Plane}
    (hA : A.Finite) : HasFiniteWitnessProperty φ (heightReal φ A) := by
  intro F hF x hx
  obtain ⟨z, hz, hmin⟩ := F.exists_min_image (fun y => height φ A y) hF
  refine ⟨z, hz, ?_⟩
  have hh : height φ A z ≤ height φ A x := by
    apply le_height_of_mem_interior_paretoHull thm21 (prop21_of_thm21 thm21) hA
      (Finset.finite_toSet F) hx
    intro y hy
    exact (hmin y hy).trans (le_add_of_nonneg_right (bot_le : (0 : ℕ∞) ≤ _))
  have hn := ENat.toNat_le_toNat hh (height_ne_top hA x)
  unfold heightReal
  exact_mod_cast hn

/-- Rescaling preserves the finite-witness inequality. -/
theorem rescaledHeight_hasFiniteWitnessProperty (φ : PlanarNorm) {A : Set Plane}
    (hA : A.Finite) (n : ℕ) : HasFiniteWitnessProperty φ (rescaledHeight φ n A) := by
  intro F hF x hx
  obtain ⟨z, hz, hzx⟩ := heightReal_hasFiniteWitnessProperty φ hA F hF x hx
  exact ⟨z, hz, mul_le_mul_of_nonneg_left hzx (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

end ParetoPeeling
