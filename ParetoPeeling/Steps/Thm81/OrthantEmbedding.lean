import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity

/-! A coordinatewise-order embedding of each signed cone. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ParetoPeeling.HigherDim

/-- Coordinate forms defining an injective order-preserving embedding of a
signed cone into the nonnegative orthant. -/
noncomputable def signedConeOrthantMap {d : ℕ} (k : Fin d) (s : Bool)
    (x : Space d) : Fin d → ℝ := fun j =>
  (if s then x k else -x k) + if j = k then 0 else x j

/-- The signed-cone map has nonnegative coordinates on the cone. -/
theorem signedConeOrthantMap_nonneg {d : ℕ} (k : Fin d) (s : Bool)
    {x : Space d} (hx : x ∈ linfCone k s) (j : Fin d) :
    0 ≤ signedConeOrthantMap k s x j := by
  have h := abs_coordinate_le_linfNorm x j
  have hn : 0 ≤ linfNorm x := norm_nonneg _
  change (if s then x k else -x k) = linfNorm x at hx
  unfold signedConeOrthantMap
  rw [hx]
  split_ifs <;> linarith [neg_abs_le (x j)]

/-- The signed-cone map is injective. -/
theorem signedConeOrthantMap_injective {d : ℕ} (k : Fin d) (s : Bool) :
    Function.Injective (signedConeOrthantMap k s) := by
  intro x y h
  have hk := congrFun h k
  have hcoord (j : Fin d) := congrFun h j
  apply PiLp.ext
  intro j
  by_cases hj : j = k
  · subst j
    simp [signedConeOrthantMap] at hk
    cases s <;> simp_all
  · have hj' := hcoord j
    simp [signedConeOrthantMap, hj] at hj'
    simp [signedConeOrthantMap] at hk
    cases s <;> simp_all

/-- Comparable points map to coordinatewise comparable points. -/
theorem signedConeOrthantMap_monotone {d : ℕ} (k : Fin d) (s : Bool)
    {x y : Space d} (hxy : ConeLE (linfCone k s) x y) :
    signedConeOrthantMap k s x ≤ signedConeOrthantMap k s y := by
  intro j
  have h := signedConeOrthantMap_nonneg k s hxy j
  simp only [signedConeOrthantMap, PiLp.sub_apply] at h ⊢
  cases s <;> simp_all <;> split_ifs at * <;> linarith

end ParetoPeeling.HigherDim
