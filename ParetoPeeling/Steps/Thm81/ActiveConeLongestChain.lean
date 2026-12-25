import ParetoPeeling.Steps.Thm81.ActiveConeChainEnumeration
import ParetoPeeling.Steps.Thm81.StrictConeInterior

/-! Longest-chain lower bounds for active-cone peeling growth. -/

open Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A longest chain in a region strictly ahead of the query supplies the
active-cone height increment when cone-facet ties are absent. -/
theorem rescaledHeight_ge_of_active_cone_longestChain {d m : ℕ}
    (active : Fin d × Bool) {n : ℕ} (hn : 0 < n)
    {A B N : Set (Space d)} (hA : A.Finite) {y : Space d} (hy : y ∈ N)
    (hm : 0 < m) (hBA : B ⊆ A) (hBN : B ⊆ N)
    (hfirst : ∀ x ∈ B, x - y ∈ interior (linfCone active.1 active.2))
    (horder : ∀ x ∈ B, ∀ z ∈ B, x ≠ z →
      ConeLE (linfCone active.1 active.2) x z →
      z - x ∈ interior (linfCone active.1 active.2))
    (hchain : (m : ℕ∞) ≤ coneLongestChain (linfCone active.1 active.2) B)
    (k cap : ℕ)
    (hbase : ∀ x ∈ B, (n : ℝ) ^ (-(1 / (d : ℝ))) * k ≤
      rescaledHeight linfNorm n A x)
    (hwitness : ∀ ks : Fin d × Bool, ks ≠ active → ∃ w ∈ A,
      (n : ℝ) ^ (-(1 / (d : ℝ))) * cap ≤ rescaledHeight linfNorm n A w ∧
      ∀ z ∈ N, w - z ∈ strictCone ks.1 ks.2) :
    min ((n : ℝ) ^ (-(1 / (d : ℝ))) * (k + m))
      ((n : ℝ) ^ (-(1 / (d : ℝ))) * cap) ≤ rescaledHeight linfNorm n A y := by
  obtain ⟨x, hx, hxorder⟩ :=
    exists_strict_cone_chain_of_le active.1 active.2 B hchain horder
  apply rescaledHeight_ge_of_active_cone_fin_chain active hn hA hy hm x
    (fun i => hBA (hx i)) (fun i => hBN (hx i))
    (fun i => mem_strictCone_of_mem_interior_linfCone _ _ (hfirst _ (hx i)))
    (fun i j hij => mem_strictCone_of_mem_interior_linfCone _ _ (hxorder i j hij)) k cap
    (fun i => hbase _ (hx i)) hwitness

end ParetoPeeling.HigherDim
