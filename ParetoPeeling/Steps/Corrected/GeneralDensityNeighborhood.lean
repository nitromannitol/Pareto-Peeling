import ParetoPeeling.Steps.Corrected.GeneralDoubledComparison
import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniform density comparison near a compact contact set -/

open Set Metric

namespace ParetoPeeling

/-- Positivity and continuity give a uniform neighborhood in which multiplying
the density by a fixed factor greater than one dominates its value on a
compact subset of the domain. -/
theorem exists_density_comparison_radius {U E : Set Plane} {f : Plane → ℝ}
    {lam : ℝ} (hU : IsOpen U) (hE : IsCompact E) (hne : E.Nonempty)
    (hEU : E ⊆ U) (hf : ContinuousOn f U) (hfpos : ∀ x ∈ U, 0 < f x)
    (hlam : 1 < lam) :
    ∃ r > 0, ∀ x ∈ E, ∀ z, dist z x < r → z ∈ U ∧ f x < lam ^ 2 * f z := by
  obtain ⟨δ, hδ, hδU⟩ := hE.exists_cthickening_subset_open hU hEU
  have hK : IsCompact (cthickening δ E) := hE.cthickening
  obtain ⟨x₀, hx₀, hmin⟩ := hE.exists_isMinOn hne (hf.mono hEU)
  have hm : 0 < f x₀ := hfpos x₀ (hEU hx₀)
  have hl : 1 < lam ^ 2 := by nlinarith
  let η := (lam ^ 2 - 1) * f x₀ / (2 * lam ^ 2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨s, hs, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hf.mono hδU)) η hη
  refine ⟨min δ s, lt_min hδ hs, ?_⟩
  intro x hx z hzx
  have hzxδ : dist z x ≤ δ := (hzx.trans_le (min_le_left δ s)).le
  have hzK : z ∈ cthickening δ E := Metric.mem_cthickening_of_dist_le z x δ E hx hzxδ
  have hxK : x ∈ cthickening δ E := Metric.self_subset_cthickening E hx
  have hdist := hcont z hzK x hxK (hzx.trans_le (min_le_right δ s))
  rw [Real.dist_eq] at hdist
  have hdiff : f x - f z < η := by have := abs_lt.mp hdist; linarith
  have hfx : f x₀ ≤ f x := hmin hx
  have hmul : lam ^ 2 * (f x - f z) < lam ^ 2 * η :=
    mul_lt_mul_of_pos_left hdiff (by positivity)
  have hηeq : lam ^ 2 * η = (lam ^ 2 - 1) * f x₀ / 2 := by
    dsimp [η]
    field_simp
  rw [hηeq] at hmul
  refine ⟨hδU hzK, ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ lam ^ 2 - 1 by linarith) (sub_nonneg.mpr hfx)]

end ParetoPeeling
