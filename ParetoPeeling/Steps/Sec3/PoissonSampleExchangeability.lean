import ParetoPeeling.Steps.Sec3.PoissonProductSizeBias
import Mathlib.Probability.ProductMeasure

/-! # Exchangeability of finite samples

Every sampled point contributes equally in expectation to a functional of
the point and the unordered set of samples. This is the exchangeability step
in the finite Poisson point-process insertion formula.
-/

open MeasureTheory ProbabilityTheory

namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- Reindexing an i.i.d. sequence by a permutation preserves its integral. -/
theorem integral_infinitePi_comp_perm (e : Equiv.Perm ℕ) (f : (ℕ → α) → ℝ) :
    (∫ Y, f (Y ∘ e) ∂(Measure.infinitePi fun _ : ℕ => ν)) =
      ∫ Y, f Y ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  let E : (ℕ → α) ≃ᵐ (ℕ → α) := MeasurableEquiv.piCongrLeft (fun _ : ℕ => α) e.symm
  have hE : MeasurePreserving E (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.infinitePi fun _ : ℕ => ν) := by
    refine ⟨E.measurable, ?_⟩
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ν) e.symm
  have heq (Y : ℕ → α) : E Y = Y ∘ e := by
    funext i
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  simpa only [heq] using hE.integral_comp' f

/-- The set formed by the first `n` terms of a sequence. -/
noncomputable def sampleFinset (Y : ℕ → α) (n : ℕ) : Finset α := by
  classical
  exact (Finset.range n).image Y

omit [MeasurableSpace α] in
/-- A transposition within the sampled range leaves the sampled set unchanged. -/
theorem sampleFinset_swap (n i : ℕ) (hi : i < n + 1) (Y : ℕ → α) :
    sampleFinset (Y ∘ Equiv.swap i n) (n + 1) = sampleFinset Y (n + 1) := by
  classical
  unfold sampleFinset
  rw [← Finset.image_image]
  congr 1
  ext j
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro hj
    refine ⟨Equiv.swap i n j, ?_, ?_⟩
    · rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · simp

/-- Each sampled point contributes equally in expectation to a symmetric
function of the point and the set of samples. -/
theorem integral_sum_sampleFinset_eq (n : ℕ) (F : α → Finset α → ℝ)
    (hint : ∀ i ∈ Finset.range (n + 1), Integrable
      (fun Y : ℕ → α => F (Y i) (sampleFinset Y (n + 1)))
      (Measure.infinitePi fun _ : ℕ => ν)) :
    (∫ Y, ∑ i ∈ Finset.range (n + 1), F (Y i) (sampleFinset Y (n + 1))
      ∂(Measure.infinitePi fun _ : ℕ => ν)) =
      (n + 1 : ℝ) * ∫ Y, F (Y n) (sampleFinset Y (n + 1))
        ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  classical
  rw [integral_finsetSum _ hint]
  have heq (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (∫ Y : ℕ → α, F (Y i) (sampleFinset Y (n + 1))
        ∂(Measure.infinitePi fun _ : ℕ => ν)) =
      ∫ Y : ℕ → α, F (Y n) (sampleFinset Y (n + 1))
        ∂(Measure.infinitePi fun _ : ℕ => ν) := by
    have h := integral_infinitePi_comp_perm ν (Equiv.swap i n)
      (fun Y => F (Y n) (sampleFinset Y (n + 1)))
    simpa only [Function.comp_apply, Equiv.swap_apply_right,
      sampleFinset_swap n i (Finset.mem_range.mp hi)] using h
  calc
    _ = ∑ _i ∈ Finset.range (n + 1),
        ∫ Y : ℕ → α, F (Y n) (sampleFinset Y (n + 1))
          ∂(Measure.infinitePi fun _ : ℕ => ν) := by
      exact Finset.sum_congr rfl fun i hi => heq i hi
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end ParetoPeeling
