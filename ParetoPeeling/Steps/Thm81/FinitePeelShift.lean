import ParetoPeeling.Steps.Thm81.FinitePeeling
import ParetoPeeling.Steps.Thm81.PeelShift

/-! Lower comparison for peeling a finite subcloud. -/

open Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- If each point of a subcloud has height at least `k` in a finite cloud,
then positive heights in the subcloud add to `k`. This is (B) in the
discrete peeling lemma of the theorem 8.1 replacement. -/
theorem heightReal_ge_add_of_subcloud {d : ℕ} (i : Fin d)
    {A B : Set (Space d)} (hA : A.Finite) (hBA : B ⊆ A) {k : ℕ}
    (hlevel : ∀ z ∈ B, (k : ℝ) ≤ heightReal linfNorm A z)
    {x : Space d} (hx : 0 < heightReal linfNorm B x) :
    (k : ℝ) + heightReal linfNorm B x ≤ heightReal linfNorm A x := by
  have hB : B ⊆ A ∩ interior (peel linfNorm A k) := by
    intro z hz
    refine ⟨hBA hz, ?_⟩
    by_cases hk : k = 0
    · simp [hk, peel]
    · apply (mem_interior_peel_iff_le_height linfNorm A z (by omega)).2
      have hnat : k ≤ (height linfNorm A z).toNat := by
        have := hlevel z hz
        change (k : ℝ) ≤ ((height linfNorm A z).toNat : ℝ) at this
        exact_mod_cast this
      have hcast : (k : ℕ∞) ≤ ((height linfNorm A z).toNat : ℕ∞) := by exact_mod_cast hnat
      simpa only [ENat.coe_toNat (height_linf_ne_top i hA z)] using hcast
  exact heightReal_ge_add_of_subset_peel linfNorm hB (height_linf_ne_top i hA x)
    (height_linf_ne_top i (hA.subset hBA) x) hx

end ParetoPeeling.HigherDim
