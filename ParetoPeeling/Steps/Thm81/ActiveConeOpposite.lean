import ParetoPeeling.Steps.Thm81.ActiveConeContact
import ParetoPeeling.Steps.Thm81.ConeGeneratorBasis

/-! Opposite active signed cones. -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- A vector nonpositive on both opposite signed cones must vanish. -/
theorem eq_zero_of_opposite_active_cones {d : ℕ} (k : Fin d) (s : Bool)
    (p : Space d)
    (h₁ : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0)
    (h₂ : ∀ q ∈ linfCone k (!s), ⟪p, q⟫_ℝ ≤ 0) : p = 0 := by
  have hzero : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ = 0 := by
    intro q hq
    have hneg := h₂ (-q) ((neg_mem_linfCone_iff k s q).2 hq)
    have hpos := h₁ q hq
    simp only [inner_neg_right] at hneg
    linarith
  have hp : p ∈ Submodule.span ℝ (linfCone k s) := by
    rw [linfCone_span_eq_top]
    exact Submodule.mem_top
  have hinner : ⟪p, p⟫_ℝ = 0 :=
    Submodule.span_induction (p := fun q _ => ⟪p, q⟫_ℝ = 0) hzero (by simp)
      (by simp +contextual [inner_add_right])
      (by simp +contextual [real_inner_smul_right]) hp
  simpa using hinner

/-- A nonzero gradient cannot activate both signs of one coordinate. -/
theorem opposite_cone_not_active_of_nonzero {d : ℕ} (k : Fin d) (s : Bool)
    {p : Space d} (hp : p ≠ 0)
    (hactive : ∀ q ∈ linfCone k s, ⟪p, q⟫_ℝ ≤ 0) :
    ¬ ∀ q ∈ linfCone k (!s), ⟪p, q⟫_ℝ ≤ 0 := by
  intro hother
  exact hp (eq_zero_of_opposite_active_cones k s p hactive hother)

end ParetoPeeling.HigherDim
