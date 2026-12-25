import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeEnclose
import ParetoPeeling.Steps.Thm81.ActiveConeRescaledGrowth
import ParetoPeeling.Steps.Thm81.StrictChains
import ParetoPeeling.Steps.Thm81.StrictConeInterior

/-! # The one-active-cone lower test (A1): chains in moving intervals as growth data

A strict longest chain of the sampled points in a moving interval `x + δe + I_{Q0}` is turned into
the `ℕ`-indexed chain required by the main active-cone growth lemma, with the query `x` at the
bottom. The first link is strictly above the query because the interval lies in `int K`. -/

open Set Filter Topology
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- The points of a moving inner interval are strictly above the base point. -/
theorem oneCone_shift_mem_strictCone {K : Set (Space d)}
    (hKs : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K)
    (hKa : ∀ q ∈ K, ∀ q' ∈ K, q + q' ∈ K)
    {e : Space d} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball e ρ ⊆ K) {δ : ℝ} (hδ : 0 < δ)
    {Q0 w : Space d} (hw : w ∈ coneInterval K Q0) :
    δ • e + w ∈ interior K := by
  have hwK : w ∈ K := hw.1
  have := coneGap_add_smul_mem_interior hKs hKa hρ hball hδ hwK
  rwa [add_comm] at this

/-- The growth-lemma chain data from a strict chain. -/
theorem oneCone_chain_hyp {active : Fin d × Bool} {Xn N0 : Set (Space d)} {x : Space d}
    {N : ℕ} (c : ℕ → Space d) (hN : 0 < N) (hcX : ∀ t < N, c t ∈ Xn)
    (hcN0 : ∀ t < N, c t ∈ N0) (hxN0 : x ∈ N0)
    (hfirst : c 0 - x ∈ strictCone active.1 active.2)
    (hlink : ∀ t, t + 1 < N → c (t + 1) - c t ∈ strictCone active.1 active.2) :
    ∃ z : ℕ → Space d, z 0 = x ∧ z N = c (N - 1) ∧ (∀ t < N, z t ∈ N0) ∧
      ∀ t < N, z (t + 1) ∈ Xn ∧ z (t + 1) - z t ∈ strictCone active.1 active.2 := by
  refine ⟨fun t => if t = 0 then x else c (t - 1), by simp, ?_, ?_, ?_⟩
  · have hNne : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
    simp [hNne]
  · intro t ht
    by_cases h0 : t = 0
    · simp [h0, hxN0]
    · simp only [h0, if_false]
      exact hcN0 (t - 1) (by omega)
  · intro t ht
    have hsucc : (if t + 1 = 0 then x else c (t + 1 - 1)) = c t := by
      simp
    refine ⟨?_, ?_⟩
    · show (if t + 1 = 0 then x else c (t + 1 - 1)) ∈ Xn
      rw [hsucc]
      exact hcX t ht
    · show (if t + 1 = 0 then x else c (t + 1 - 1)) -
          (if t = 0 then x else c (t - 1)) ∈ strictCone active.1 active.2
      rw [hsucc]
      by_cases h0 : t = 0
      · subst h0
        simpa using hfirst
      · simp only [h0, if_false]
        have hl := hlink (t - 1) (by omega)
        have hidx : t - 1 + 1 = t := by omega
        rw [hidx] at hl
        exact hl

end ParetoPeeling.HigherDim
