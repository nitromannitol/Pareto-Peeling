import ParetoPeeling.Defs.HigherDim

/-! # The one-active-cone lower test (A1): a globally continuous version of a smooth test

The main lemmas of the lower viscosity argument (`eventually_rescaled_active_cone_chain_growth`,
`eventually_uniform_lower_test`) take a globally continuous test function. A smooth test function
`ψ` at `x0` is continuous on an open neighbourhood of `x0`, so it agrees near `x0` with a globally
continuous function, obtained by a continuous cutoff. The cutoff does not change `ψ` near `x0`, so
the value, the differentiability, and the gradient at `x0` are unchanged. -/

open Set Filter Topology
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- A smooth test function at `x0` agrees, on a ball about `x0`, with a globally continuous
function. -/
theorem oneCone_cutoff {d : ℕ} {ψ : Space d → ℝ} {x0 : Space d}
    (hψ : IsSmoothTestFunctionAt ψ x0) :
    ∃ ψ' : Space d → ℝ, Continuous ψ' ∧ ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ y ∈ Metric.ball x0 r₁, ψ' y = ψ y := by
  obtain ⟨V, hVn, hψV⟩ := hψ
  set W0 : Set (Space d) := interior V with hW0def
  have hW0o : IsOpen W0 := isOpen_interior
  have hx0W0 : x0 ∈ W0 := mem_interior_iff_mem_nhds.2 hVn
  have hψc : ContinuousOn ψ W0 := hψV.continuousOn.mono interior_subset
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 (hW0o.mem_nhds hx0W0)
  set r₂ : ℝ := ε₀ / 2 with hr₂def
  have hr₂ : 0 < r₂ := by rw [hr₂def]; positivity
  set χ : Space d → ℝ := fun y => min 1 (max 0 (2 - 2 * dist y x0 / r₂)) with hχdef
  have hχc : Continuous χ := by
    rw [hχdef]
    fun_prop
  refine ⟨fun y => χ y * ψ y, ?_, r₂ / 2, by positivity, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ W0
    · have hψy : ContinuousAt ψ y := (hψc y hy).continuousAt (hW0o.mem_nhds hy)
      exact hχc.continuousAt.mul hψy
    · have hfar : r₂ < dist y x0 := by
        by_contra hle
        push Not at hle
        exact hy (hball (Metric.mem_ball.2 (by rw [hr₂def] at hle; linarith)))
      have hdist : ∀ᶠ z in 𝓝 y, r₂ < dist z x0 :=
        (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hfar)
      have hev : (fun z => χ z * ψ z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hdist] with z hz
        have h1 : 2 - 2 * dist z x0 / r₂ ≤ 0 := by
          have h2 : 2 ≤ 2 * dist z x0 / r₂ := by
            rw [le_div_iff₀ hr₂]
            linarith
          linarith
        have hχz : χ z = 0 := by
          rw [hχdef]
          show min 1 (max 0 (2 - 2 * dist z x0 / r₂)) = 0
          rw [max_eq_left h1, min_eq_right zero_le_one]
        show χ z * ψ z = 0
        rw [hχz, zero_mul]
      exact continuousAt_const.congr hev.symm
  · intro y hy
    have hle : dist y x0 ≤ r₂ / 2 := (Metric.mem_ball.1 hy).le
    have h2 : 1 ≤ 2 - 2 * dist y x0 / r₂ := by
      have h3 : 2 * dist y x0 / r₂ ≤ 1 := by
        rw [div_le_iff₀ hr₂]
        linarith
      linarith
    show χ y * ψ y = ψ y
    have hχ1 : χ y = 1 := by
      rw [hχdef]
      show min 1 (max 0 (2 - 2 * dist y x0 / r₂)) = 1
      rw [max_eq_right (by linarith), min_eq_left h2]
    rw [hχ1, one_mul]

end ParetoPeeling.HigherDim
