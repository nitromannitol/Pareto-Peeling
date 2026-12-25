import ParetoPeeling.Statements.Section7
import ParetoPeeling.Infra.NormGeometry
import ParetoPeeling.Proofs.Sec2.Duality

/-! # Reduction of Proposition 7.1 (`prop:degenerate-directions`) to Lemmas 7.1-7.3

Proposition 7.1 is reduced to three statements
about a smooth `ψ` touching the lower half-relaxed limit `u_*` from below at `x₀ ∈ U`, writing `ξ = Dψ(x₀)`:
(i) `ξ ≠ 0` (Lemma 7.3, `Lemma73NonzeroStmt`), (ii) `sup_{p ∈ 𝒩*} ⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ 0` (Lemma 7.2), and
(iii) if `⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ 0` for some `p ∈ 𝒩*`, then `⟨ξ, v_p⟩⟨ξ, w_p⟩ > 0` (Lemma 7.1, `Lemma71DualOneStmt`);
then `H̄_φ(ξ) > 0` "follows from the explicit formula eq. `eq:effective-hamiltonian`".

Main results:
* `PlanarNorm.effHamiltonian_pos_of_mem_cornerSet`: the deterministic step, from eq. `eq:effective-hamiltonian`:
if `p ∈ 𝒩*` and `⟨ξ, v_p⟩⟨ξ, w_p⟩ > 0` then `H̄_φ(ξ) > 0`. It uses `|v_p × w_p| > 0`
  (`PlanarNorm.isFlatConeBasis_flatW_flatV`) and `H̄_φ(ξ) < ∞` (first conjunct of Proposition 2.6, `prop26`), so
  the real `H̄_φ = (H̄_φ)_{EReal}.toReal` is positive.
* `prop71_of_lemmas : Lemma71DualOneStmt → Lemma72DualTwoExistsStmt → Lemma73NonzeroStmt →
  Prop71DegenerateDirectionsStmt`.

**Why the attained form of Lemma 7.2.** Step (ii) is used through (iii), whose hypothesis
needs a `p ∈ 𝒩*` with `⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ 0`, so the reduction needs `Lemma72DualTwoExistsStmt`. The printed form
`Lemma72DualTwoStmt` does not give it when `𝒩*` is infinite, and no deterministic argument can bridge the gap:
take a symmetric norm whose unit ball has infinitely many facets accumulating at one point `q_∞` of `{φ = 1}`
from one side, every facet lying strictly on one side of the line `ℝ q_∞`, and `ξ ⊥ q_∞`, `ξ ≠ 0`. For each
facet the two normalized endpoints `v_p, -w_p` are on the same side of `ξ^⊥`, so `⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for every
`p ∈ 𝒩*`, while `⟨ξ, v_p⟩ → 0` along the accumulating facets, so the supremum is `0`, not attained, and
`H̄_φ(ξ) = 0`. Thus (i), the printed (ii) and (iii) hold for this `ξ` and the conclusion `H̄_φ(ξ) > 0` fails. The
proof of Lemma 7.2 argues by contradiction from "`⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for every `p ∈ 𝒩*`"
and so proves the attained form, which is the hypothesis taken here.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

namespace PlanarNorm

/-- The deterministic step of the reduction of Proposition 7.1,
from the explicit formula eq. `eq:effective-hamiltonian`: if `p ∈ 𝒩*` and `⟨ξ, v_p⟩⟨ξ, w_p⟩ > 0`, then
the term `⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p|` of the supremum is positive (`v_p × w_p = -(w_p × v_p) < 0` by
eq. `eq:normball-facets`), hence `H̄_φ(ξ) > 0`; `H̄_φ(ξ) < ∞` (Proposition 2.6) makes the real value positive. -/
theorem effHamiltonian_pos_of_mem_cornerSet {φ : PlanarNorm} {ξ p : Plane} (hp : p ∈ φ.cornerSet)
    (h : 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ) : 0 < φ.effHamiltonian ξ := by
  obtain ⟨-, -, hwv, -⟩ := isFlatConeBasis_flatW_flatV hp
  have hcross : 0 < |cross (φ.flatV p) (φ.flatW p)| := by
    refine abs_pos.mpr ?_
    have hanti : cross (φ.flatV p) (φ.flatW p) = -cross (φ.flatW p) (φ.flatV p) := by
      simp only [cross]; ring
    rw [hanti]
    exact neg_ne_zero.mpr hwv.ne'
  have hterm : (0 : EReal) <
      ((⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| : ℝ) : EReal) :=
    EReal.coe_pos.mpr (div_pos h hcross)
  have hle : ((⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| : ℝ) : EReal) ≤
      φ.effHamiltonianE ξ :=
    le_max_of_le_left (le_iSup₂_of_le (f := fun q (_ : q ∈ φ.cornerSet) =>
      ((⟪ξ, φ.flatV q⟫_ℝ * ⟪ξ, φ.flatW q⟫_ℝ / |cross (φ.flatV q) (φ.flatW q)| : ℝ) : EReal)) p hp le_rfl)
  exact EReal.toReal_pos (hterm.trans_le hle) ((prop26 φ).1 ξ)

end PlanarNorm

/-- **Proposition 7.1** (`prop:degenerate-directions`) from
Lemma 7.1 (`Lemma71DualOneStmt`), the attained form of Lemma 7.2 (`Lemma72DualTwoExistsStmt`, see the module
docstring) and Lemma 7.3 (`Lemma73NonzeroStmt`), following the reduction: on the intersection of
the three events of probability 1, Lemma 7.3 gives `Dψ(x₀) ≠ 0`, Lemma 7.2 a `p ∈ 𝒩*` with
`⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`, Lemma 7.1 makes it `> 0`, and eq. `eq:effective-hamiltonian` gives
`H̄_φ(Dψ(x₀)) > 0` (`PlanarNorm.effHamiltonian_pos_of_mem_cornerSet`). -/
theorem prop71_of_lemmas (h71 : Lemma71DualOneStmt.{u}) (h72 : Lemma72DualTwoExistsStmt.{u})
    (h73 : Lemma73NonzeroStmt.{u}) : Prop71DegenerateDirectionsStmt.{u} := by
  intro φ U f hφ hU hUb hf Ω _ P _ X hX
  filter_upwards [h71 φ U f hφ hU hUb hf Ω P X hX, h72 φ U f hφ hU hUb hf Ω P X hX,
    h73 φ U f hφ hU hUb hf Ω P X hX] with ω h1 h2 h3
  intro x₀ hx₀ ψ hψ htouch
  have hne := h3 x₀ hx₀ ψ hψ htouch
  obtain ⟨p, hp, hnonneg⟩ := h2 x₀ hx₀ ψ hψ htouch hne
  exact PlanarNorm.effHamiltonian_pos_of_mem_cornerSet hp (h1 x₀ hx₀ p hp ψ hψ htouch hne hnonneg)

end ParetoPeeling
