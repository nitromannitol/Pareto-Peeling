import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeStep

/-! # The one-active-cone lower bound (A1): passage to the limit along a recovery sequence

The eventual one-sample inequalities of `oneCone_query_lower`, evaluated along a recovering sequence
of samples `k j → ∞` and queries `y j → x0` with heights `uj j → c0`, give the limit inequality at
`x0`. -/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- Limit of the one-sample inequalities along a recovering sequence. -/
theorem oneCone_limit_ineq {d : ℕ} (hd : 0 < d) {p e Q0 x0 : Space d}
    {μ η ε εMI G c0 ψx0 : ℝ} {k : ℕ → ℕ} {y : ℕ → Space d} {uj : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hy : Tendsto y atTop (𝓝 x0))
    (hu : Tendsto uj atTop (𝓝 c0))
    (h : ∀ᶠ j in atTop,
      ψx0 + ⟪p, Q0⟫_ℝ + ⟪p, y j - x0⟫_ℝ + μ * ⟪p, e⟫_ℝ
          - η * (‖y j - x0‖ + μ * ‖e‖ + Real.sqrt (d : ℝ) * ‖Q0‖) - ε
        - ((k j : ℝ)) ^ (-(1 / (d : ℝ))) + G - εMI ≤ uj j) :
    ψx0 + ⟪p, Q0⟫_ℝ + μ * ⟪p, e⟫_ℝ
        - η * (μ * ‖e‖ + Real.sqrt (d : ℝ) * ‖Q0‖) - ε + G - εMI ≤ c0 := by
  have hyx : Tendsto (fun j => y j - x0) atTop (𝓝 0) := by
    simpa using hy.sub_const x0
  have hin : Tendsto (fun j => ⟪p, y j - x0⟫_ℝ) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := p) : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)).inner hyx
  have hnm : Tendsto (fun j => ‖y j - x0‖) atTop (𝓝 0) := by
    simpa using hyx.norm
  have hkt : Tendsto (fun j => ((k j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hpos : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.2 (Nat.cast_pos.2 hd)
  have hs : Tendsto (fun j => ((k j : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hpos).comp hkt
  have hF : Continuous (fun q : ℝ × ℝ × ℝ => ψx0 + ⟪p, Q0⟫_ℝ + q.1 + μ * ⟪p, e⟫_ℝ
      - η * (q.2.1 + μ * ‖e‖ + Real.sqrt (d : ℝ) * ‖Q0‖) - ε - q.2.2 + G - εMI) := by
    fun_prop
  have hlim := (hF.tendsto (0, 0, 0)).comp (hin.prodMk_nhds (hnm.prodMk_nhds hs))
  have hfin := le_of_tendsto_of_tendsto hlim hu h
  simpa only [zero_add, add_zero, sub_zero] using hfin

end ParetoPeeling.HigherDim
