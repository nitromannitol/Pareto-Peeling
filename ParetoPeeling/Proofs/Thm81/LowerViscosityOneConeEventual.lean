import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeLimit
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeLocal

/-! # The one-active-cone lower bound (A1): the eventual limit at a contact point

Given a recovering sequence of samples and queries, the eventual one-sample inequalities
(`oneCone_query_lower`) hold along the sequence, and their limit gives the inequality at the contact
point. All parameter facts are stated for queries in a fixed ball, so the statement is pure
composition. -/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- Along a recovering sequence, the one-sample inequalities pass to the contact point. -/
theorem oneCone_eventual_limit (hd : 0 < d) (active : Fin d × Bool) {p : Space d}
    (hp : ∀ w ∈ linfCone active.1 active.2, ⟪p, w⟫_ℝ ≤ 0)
    (hKs : ∀ q ∈ linfCone active.1 active.2, ∀ t : ℝ, 0 ≤ t → t • q ∈ linfCone active.1 active.2)
    (hKa : ∀ q ∈ linfCone active.1 active.2, ∀ q' ∈ linfCone active.1 active.2,
      q + q' ∈ linfCone active.1 active.2)
    {e : Space d} {ρe : ℝ} (hρe : 0 < ρe)
    (hball : Metric.ball e ρe ⊆ linfCone active.1 active.2)
    {ψ : Space d → ℝ} {x0 : Space d} (hc0 : 0 < ψ x0)
    {η ε εMI G ρ rT r0 rN ζ : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ) (hζ : 0 < ζ)
    (hTaylor : ∀ w : Space d, ‖w - x0‖ < rT → ψ x0 + ⟪p, w - x0⟫_ℝ - η * ‖w - x0‖ ≤ ψ w)
    {N : Set (Space d)} (hN : ∀ w : Space d, ‖w - x0‖ < rN → w ∈ N)
    {Q0 Q a : Space d} {μ : ℝ} (hμ : 0 < μ)
    (hb : ‖a - x0 - (μ + μ) • e‖ < μ * ρe / 2)
    (hQ : Q0 - Q - (2 * μ) • e ∈ linfCone active.1 active.2)
    {X : ℕ → Set (Space d)} (hfinX : ∀ n : ℕ, 1 ≤ n → (X n).Finite)
    (hstrictX : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ z ∈ X n, x ≠ z →
      ConeLE (linfCone active.1 active.2) x z → z - x ∈ interior (linfCone active.1 active.2))
    (hlowE : ∀ᶠ n : ℕ in atTop, ∀ w ∈ closedBall x0 r0, ψ w - ε < rescaledHeight linfNorm n (X n) w)
    (hwitE : ∀ᶠ n : ℕ in atTop, ∀ ks : Fin d × Bool, ks ≠ active → ∃ w ∈ X n,
      ψ x0 + ρ < rescaledHeight linfNorm n (X n) w ∧ ∀ z ∈ N, w - z ∈ strictCone ks.1 ks.2)
    (hMBE : ∀ᶠ n : ℕ in atTop, |(n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((coneLongestChain (linfCone active.1 active.2)
        (X n ∩ {w | w - a ∈ coneInterval (linfCone active.1 active.2) Q})).toNat : ℝ) - G| ≤ εMI)
    (hGε : 0 < G - εMI)
    (hRr0 : ∀ y : Space d, ‖y - x0‖ < ζ → oneConeRad e Q0 x0 y μ ≤ r0)
    (hRrT : ∀ y : Space d, ‖y - x0‖ < ζ → oneConeRad e Q0 x0 y μ < rT)
    (hRrN : ∀ y : Space d, ‖y - x0‖ < ζ → oneConeRad e Q0 x0 y μ < rN)
    (hL0 : ∀ y : Space d, ‖y - x0‖ < ζ → 0 ≤ oneConeBase p e Q0 x0 y (ψ x0) μ η ε)
    (hcap : ∀ y : Space d, ‖y - x0‖ < ζ →
      oneConeBase p e Q0 x0 y (ψ x0) μ η ε + G + εMI ≤ ψ x0 + ρ)
    {k : ℕ → ℕ} {y : ℕ → Space d} (hk : Tendsto k atTop atTop) (hy : Tendsto y atTop (𝓝 x0))
    (hu : Tendsto (fun j => rescaledHeight linfNorm (k j) (X (k j)) (y j)) atTop (𝓝 (ψ x0))) :
    ψ x0 + ⟪p, Q0⟫_ℝ + μ * ⟪p, e⟫_ℝ
        - η * (μ * ‖e‖ + Real.sqrt (d : ℝ) * ‖Q0‖) - ε + G - εMI ≤ ψ x0 := by
  have hyb : ∀ᶠ j in atTop, ‖y j - x0‖ < ζ := by
    filter_upwards [hy.eventually (ball_mem_nhds x0 hζ)] with j hj
    simpa [dist_eq_norm] using hj
  have hyc : ∀ᶠ j in atTop, ‖x0 - y j‖ < μ * ρe / 2 := by
    filter_upwards [hy.eventually (ball_mem_nhds x0 (half_pos (mul_pos hμ hρe)))] with j hj
    have hj' : ‖y j - x0‖ < μ * ρe / 2 := by simpa [dist_eq_norm] using hj
    rwa [norm_sub_rev]
  have hkn : ∀ᶠ j in atTop, 1 ≤ k j := hk.eventually_ge_atTop 1
  have hlowJ := hk.eventually hlowE
  have hwitJ := hk.eventually hwitE
  have hMBJ := hk.eventually hMBE
  have hP : ∀ᶠ j in atTop,
      ψ x0 + ⟪p, Q0⟫_ℝ + ⟪p, y j - x0⟫_ℝ + μ * ⟪p, e⟫_ℝ
          - η * (‖y j - x0‖ + μ * ‖e‖ + Real.sqrt (d : ℝ) * ‖Q0‖) - ε
        - ((k j : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) + G - εMI ≤ rescaledHeight linfNorm (k j) (X (k j)) (y j) := by
    filter_upwards [hyb, hyc, hkn, hlowJ, hwitJ, hMBJ] with j h1 h2 h3 h4 h5 h6
    exact oneCone_query_lower active hp hKs hKa hρe hball hc0 hη hρ hTaylor hN hμ hb h2 hQ
      h3 (hfinX _ h3) (hstrictX _ h3)
      (fun w hw => h4 w (mem_closedBall.2 (by rwa [dist_eq_norm])))
      h5 h6 hGε (hRr0 _ h1) (hRrT _ h1) (hRrN _ h1) (hL0 _ h1) (hcap _ h1)
  exact oneCone_limit_ineq hd hk hy hu hP

end ParetoPeeling.HigherDim
