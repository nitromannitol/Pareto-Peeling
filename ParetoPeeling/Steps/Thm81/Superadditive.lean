import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic

/-! The deterministic Fekete step used for the Poisson chain shape. -/

open Filter Set
open scoped Topology

namespace ParetoPeeling.HigherDim

/-- A superadditive sequence with bounded normalized values has a normalized limit. -/
theorem superadditive_normalized_tendsto (u : ℕ → ℝ)
    (h : ∀ m n, u m + u n ≤ u (m + n))
    (hb : BddAbove (Set.range fun n : ℕ => u n / n)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => u n / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, n ≠ 0 → u n / n ≤ L := by
  have hs : Subadditive (fun n => -u n) := by
    intro m n
    dsimp
    linarith [h m n]
  obtain ⟨B, hB⟩ := hb
  have hb' : BddBelow (Set.range fun n : ℕ => -u n / n) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn := hB (Set.mem_range_self n)
    simpa only [neg_div] using neg_le_neg hn
  refine ⟨-hs.lim, ?_, ?_⟩
  · have ht := (hs.tendsto_lim hb').neg
    simpa only [neg_div, neg_neg] using ht
  · intro n hn
    have hle := hs.lim_le_div hb' hn
    have hneg := neg_le_neg hle
    simpa only [neg_div, neg_neg] using hneg

/-- Monotonicity extends a normalized limit along integer times to all real times. -/
theorem normalized_tendsto_real_of_nat (F : ℝ → ℝ) (hmono : Monotone F) (L : ℝ)
    (hlim : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => F t / t) atTop (𝓝 L) := by
  have hl : Tendsto (fun t : ℝ => F ⌊t⌋₊ / t) atTop (𝓝 L) := by
    have ht := (hlim.comp tendsto_nat_floor_atTop).mul
      (tendsto_nat_floor_div_atTop (R := ℝ))
    have heq : (fun t : ℝ => F ⌊t⌋₊ / ⌊t⌋₊ * (⌊t⌋₊ / t)) =ᶠ[atTop]
        (fun t : ℝ => F ⌊t⌋₊ / t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hn : (⌊t⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.mpr ht).ne'
      field_simp
    simpa using ht.congr' heq
  have hu : Tendsto (fun t : ℝ => F ⌈t⌉₊ / t) atTop (𝓝 L) := by
    have ht := (hlim.comp tendsto_nat_ceil_atTop).mul
      (tendsto_nat_ceil_div_atTop (R := ℝ))
    have heq : (fun t : ℝ => F ⌈t⌉₊ / ⌈t⌉₊ * (⌈t⌉₊ / t)) =ᶠ[atTop]
        (fun t : ℝ => F ⌈t⌉₊ / t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hn : (⌈t⌉₊ : ℝ) ≠ 0 := by
        have h : (0 : ℝ) < ⌈t⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil t)
        exact ne_of_gt h
      field_simp
    simpa using ht.congr' heq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (hmono (Nat.floor_le (by linarith))) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (hmono (Nat.le_ceil t)) (by linarith)

/-- The normalized limit for a monotone, superadditive expectation at real times. -/
theorem superadditive_normalized_tendsto_real (F : ℝ → ℝ) (hmono : Monotone F)
    (hadd : ∀ m n : ℕ, F m + F n ≤ F (m + n))
    (hb : BddAbove (Set.range fun n : ℕ => F n / n)) :
    ∃ L : ℝ, Tendsto (fun t : ℝ => F t / t) atTop (𝓝 L) ∧
      ∀ n : ℕ, n ≠ 0 → F n / n ≤ L := by
  obtain ⟨L, hlim, hbound⟩ := superadditive_normalized_tendsto (fun n => F n)
    (by simpa using hadd) hb
  exact ⟨L, normalized_tendsto_real_of_nat F hmono L hlim, hbound⟩

end ParetoPeeling.HigherDim
