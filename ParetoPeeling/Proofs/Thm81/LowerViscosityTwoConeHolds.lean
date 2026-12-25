import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeB2
import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeSign
import ParetoPeeling.Steps.Thm81.LowerViscosityTwoConeStatement

/-! # The two-active-cone input (A2) holds almost surely

`thm81LowerTwoConeAE_holds` proves the named input `Thm81LowerTwoConeAE` in its smooth-test form
(`Steps/Thm81/LowerViscosityTwoConeStatement.lean`).

Let the distinct signed cones `(k, s)` and `(j, t)` be active at the gradient `p` of a smooth lower
test:
* if `j = k`, then `s ≠ t`, and the opposite signs at one index force `p = 0`;
* if `j ≠ k` and `s ≠ t`, then `p k + p j = 0` and `p` vanishes off `{k, j}`, so the derivative is
  `c0 * (v k - v j)`, excluded almost surely by `twoCone_B1_ae`;
* if `j ≠ k` and `s = t`, then `p k = p j` and the derivative is `c0 * (v k + v j)`, excluded
  almost surely by `twoCone_B2_ae`.

The almost-sure events for the finitely many ordered pairs are combined with `Filter.eventually_all`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

universe v

theorem thm81LowerTwoConeAE_holds : Thm81LowerTwoConeAE.{v} := by
  intro d hd U hU hbd hEff Ω _ P _ X hX
  have hpair : ∀ k j : Fin d, ∀ᵐ ω ∂P, j ≠ k → ∀ x0 ∈ U, ∀ ψ : Space d → ℝ,
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0 →
      IsSmoothTestFunctionAt ψ x0 →
      (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r,
        ψ y ≤ (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal) →
      ψ x0 = (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal →
      (∀ c0 : ℝ, (∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k - v j)) → False) ∧
        (∀ c0 : ℝ, (∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k + v j)) → False) := by
    intro k j
    by_cases hjk : j ≠ k
    · filter_upwards [twoCone_B1_ae hd k j hjk U hU hbd hEff X hX,
        twoCone_B2_ae hd k j hjk U hU hbd hEff X hX] with ω h1 h2
      intro _ x0 hx0 ψ hpos hsm htouch heq
      exact ⟨h1 x0 hx0 ψ hpos hsm htouch heq, h2 x0 hx0 ψ hpos hsm htouch heq⟩
    · exact ae_of_all _ (fun ω h => absurd h hjk)
  have hGood : ∀ᵐ ω ∂P, ∀ k j : Fin d, j ≠ k → ∀ x0 ∈ U, ∀ ψ : Space d → ℝ,
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0 →
      IsSmoothTestFunctionAt ψ x0 →
      (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r,
        ψ y ≤ (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal) →
      ψ x0 = (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal →
      (∀ c0 : ℝ, (∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k - v j)) → False) ∧
        (∀ c0 : ℝ, (∀ v : Space d, fderiv ℝ ψ x0 v = c0 * (v k + v j)) → False) :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun j => hpair k j
  filter_upwards [hGood] with ω hω
  intro x0 hx0 ψ hpos hsm htouch heq ks ks' hne hA hB
  obtain ⟨k, s⟩ := ks
  obtain ⟨j, t⟩ := ks'
  have hA' : ∀ q ∈ linfCone k s, ⟪gradient ψ x0, q⟫_ℝ ≤ 0 := hA
  have hB' : ∀ q ∈ linfCone j t, ⟪gradient ψ x0, q⟫_ℝ ≤ 0 := hB
  by_cases hjk : j = k
  · have hst : s ≠ t := by
      rintro rfl
      exact hne (by rw [hjk])
    have ht : t = !s := by
      revert hst
      cases s <;> cases t <;> decide
    have hB'' : ∀ q ∈ linfCone k (!s), ⟪gradient ψ x0, q⟫_ℝ ≤ 0 := by
      rw [← ht, ← hjk]
      exact hB'
    ext l
    simpa using same_index_active_zero hA' hB'' l
  · have hjk' : j ≠ k := hjk
    obtain ⟨hthin, hrefl⟩ := hω k j hjk' x0 hx0 ψ hpos hsm htouch heq
    have hvan := two_active_abs_eq hjk' hA' hB'
    have hsr := two_active_sign_rel hjk' hA' hB'
    have hinner : ∀ v : Space d, fderiv ℝ ψ x0 v = ⟪gradient ψ x0, v⟫_ℝ := by
      intro v
      simp only [gradient, InnerProductSpace.toDual_symm_apply]
    exfalso
    by_cases hst : s = t
    · have hpeq : (gradient ψ x0) k = (gradient ψ x0) j := hsr.2 hst
      exact hrefl ((gradient ψ x0) k) (fun v => by
        rw [hinner v, inner_eq_two_coords hjk' hvan.2.1 v, hpeq]
        ring)
    · have hsum : (gradient ψ x0) k + (gradient ψ x0) j = 0 := hsr.1 hst
      have hj' : (gradient ψ x0) j = -(gradient ψ x0) k := by linarith
      exact hthin ((gradient ψ x0) k) (fun v => by
        rw [hinner v, inner_eq_two_coords hjk' hvan.2.1 v, hj']
        ring)

end ParetoPeeling.HigherDim
