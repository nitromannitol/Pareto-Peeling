import ParetoPeeling.Steps.Thm81.PoissonCollisions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Disjoint fine covers for almost-sure general position. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- Disjoint finite cells of vanishing maximal mass give almost-sure
injectivity of a projection on the Poisson cloud. -/
theorem poisson_ae_projection_injective_of_disjoint_covers {d : ℕ} {Ω α : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Set (Space d)) (hBfin : μ B < ∞)
    (f : Space d → α) (m : ℕ → ℕ) (C : ∀ n, Fin (m n) → Set (Space d))
    (hC : ∀ n i, MeasurableSet (C n i)) (hsub : ∀ n i, C n i ⊆ B)
    (hdisj : ∀ n, Pairwise (Function.onFun Disjoint (C n)))
    (hcover : ∀ n, ∀ x ∈ B, ∀ y ∈ B, f x = f y →
      ∃ i, x ∈ C n i ∧ y ∈ C n i)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hεnonneg : ∀ n, 0 ≤ ε n)
    (hmass : ∀ n i, μ.real (C n i) ≤ ε n) :
    ∀ᵐ ω ∂P, Set.InjOn f (X ω ∩ B) := by
  have hfin (n : ℕ) (i : Fin (m n)) : μ (C n i) < ∞ :=
    lt_of_le_of_lt (measure_mono (hsub n i)) hBfin
  apply poisson_ae_projection_injective_of_cell_covers hX B f m C hC hfin hcover
  have hbound (n : ℕ) :
      (∑ i, (μ (C n i)).toReal ^ 2) ≤ ε n * μ.real B := by
    have hsum : (∑ i, μ.real (C n i)) ≤ μ.real B := by
      rw [← measureReal_iUnion_fintype (hdisj n) (hC n) (fun i => (hfin n i).ne)]
      exact measureReal_mono (iUnion_subset (hsub n)) hBfin.ne
    calc
      _ ≤ ∑ i, ε n * μ.real (C n i) := by
        apply Finset.sum_le_sum
        intro i hi
        change (μ.real (C n i)) ^ 2 ≤ ε n * μ.real (C n i)
        nlinarith [measureReal_nonneg (μ := μ) (s := C n i), hmass n i]
      _ = ε n * ∑ i, μ.real (C n i) := (Finset.mul_sum ..).symm
      _ ≤ ε n * μ.real B := mul_le_mul_of_nonneg_left hsum (hεnonneg n)
  have ht : Tendsto (fun n => ε n * μ.real B) atTop (𝓝 0) := by
    simpa using hε.mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => Finset.sum_nonneg fun i hi => sq_nonneg _) hbound

/-- Fibers of a nonzero linear functional on Euclidean space have zero
Lebesgue measure. -/
theorem volume_linear_functional_fiber {d : ℕ} (L : Space d →ₗ[ℝ] ℝ)
    (hL : L ≠ 0) (a : ℝ) : volume {x : Space d | L x = a} = 0 := by
  have hk : L.ker ≠ ⊤ := by
    intro h
    apply hL
    exact LinearMap.ker_eq_top.mp h
  have hker : volume (L.ker : Set (Space d)) = 0 := Measure.addHaar_submodule volume L.ker hk
  by_cases hempty : {x : Space d | L x = a} = ∅
  · simp [hempty]
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hset : {y : Space d | L y = a} =
        (fun y : Space d => y + (-x)) ⁻¹' (L.ker : Set (Space d)) := by
      ext y
      change L y = a ↔ L (y + -x) = 0
      rw [map_add, map_neg]
      have hx' : L x = a := hx
      constructor <;> intro h <;> linarith
    rw [hset, measure_preimage_add_right, hker]

/-- The sum and difference of two distinct coordinate projections have
null fibers under Lebesgue measure. -/
theorem volume_coordinate_sum_diff_fiber {d : ℕ} (j k : Fin d) (hjk : j ≠ k)
    (a : ℝ) : volume {x : Space d | x j - x k = a} = 0 ∧
      volume {x : Space d | x j + x k = a} = 0 := by
  let p : Space d →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
  let q : Space d →ₗ[ℝ] ℝ := EuclideanSpace.projₗ k
  have hpq : (p - q) ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (EuclideanSpace.single j (1 : ℝ))
    simp [p, q, EuclideanSpace.projₗ, Ne.symm hjk] at he
  have hps : (p + q) ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (EuclideanSpace.single j (1 : ℝ))
    simp [p, q, EuclideanSpace.projₗ, Ne.symm hjk] at he
  constructor
  · exact volume_linear_functional_fiber (p - q) hpq a
  · exact volume_linear_functional_fiber (p + q) hps a

end ParetoPeeling.HigherDim
