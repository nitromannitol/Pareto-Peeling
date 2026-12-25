import ParetoPeeling.Steps.Sec4.Lemma44

/-! # Lemma 4.4 (comparison principle): proofs of the steps

Proofs of the two steps of `ParetoPeeling.Steps.Sec4.Lemma44` and of Lemma 4.4 (`lemma:comparison-principle`).

* `PlanarNorm.effHamiltonianE_smul`, `PlanarNorm.effHamiltonian_smul`: `H̄_φ` is positively homogeneous of degree 2,
  `H̄_φ(t ξ) = t² H̄_φ(ξ)` for `t > 0` (each term `⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p|` of eq. `eq:effective-hamiltonian`
  is a quadratic form in `ξ`). The real-valued form holds for every `ξ`, including a
  hypothetical `H̄_φ(ξ) = ∞` (then both sides are `0`), so Proposition 2.6 is not needed.
* `lemma44ScalingStep_holds`, `lemma44StrictComparisonStep_holds`: the two steps, from
  `IsViscositySubsolution.const_mul` and `sub_le_of_isViscositySubsolution_of_lt` of
  `ParetoPeeling.Infra.Comparison`.
* `lemma44_comparison`: `Lemma44ComparisonStmt`.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- Multiplication by a positive real commutes with suprema in `EReal`. -/
lemma ereal_coe_mul_iSup {ι : Sort*} {c : ℝ} (hc : 0 < c) (g : ι → EReal) :
    (c : EReal) * ⨆ i, g i = ⨆ i, (c : EReal) * g i := by
  have key : ∀ d : ℝ, 0 < d → ∀ g : ι → EReal, ⨆ i, (d : EReal) * g i ≤ (d : EReal) * ⨆ i, g i :=
    fun d hd g => iSup_le fun i => mul_le_mul_of_nonneg_left (le_iSup g i) (by exact_mod_cast hd.le)
  refine le_antisymm ?_ (key c hc g)
  have hcc : ∀ x : EReal, (c : EReal) * ((c⁻¹ : ℝ) * x) = x := fun x => by
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
  have hcc' : ∀ x : EReal, ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := fun x => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
  calc (c : EReal) * ⨆ i, g i = (c : EReal) * ⨆ i, ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * g i) := by
        simp_rw [hcc']
    _ ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) * ⨆ i, (c : EReal) * g i) :=
        mul_le_mul_of_nonneg_left (key _ (inv_pos.2 hc) _) (by exact_mod_cast hc.le)
    _ = ⨆ i, (c : EReal) * g i := hcc _

namespace PlanarNorm

/-- **Homogeneity of degree 2 of `H̄_φ`**, `EReal`-valued (eq. `eq:effective-hamiltonian`):
`H̄_φ(t ξ) = t² H̄_φ(ξ)` for `t > 0`. -/
lemma effHamiltonianE_smul (φ : PlanarNorm) {t : ℝ} (ht : 0 < t) (ξ : Plane) :
    φ.effHamiltonianE (t • ξ) = ((t ^ 2 : ℝ) : EReal) * φ.effHamiltonianE ξ := by
  have hc : (0 : ℝ) < t ^ 2 := by positivity
  have hterm : ∀ p : Plane,
      ((⟪t • ξ, φ.flatV p⟫_ℝ * ⟪t • ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| : ℝ) : EReal) =
        ((t ^ 2 : ℝ) : EReal) *
          ((⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| : ℝ) : EReal) := by
    intro p
    rw [← EReal.coe_mul, real_inner_smul_left, real_inner_smul_left]
    congr 1
    ring
  have hmono : Monotone fun x : EReal => ((t ^ 2 : ℝ) : EReal) * x :=
    fun a b h => mul_le_mul_of_nonneg_left h (by exact_mod_cast hc.le)
  unfold PlanarNorm.effHamiltonianE
  simp_rw [hterm, ← ereal_coe_mul_iSup hc]
  rw [hmono.map_max, mul_zero]

/-- **Homogeneity of degree 2 of `H̄_φ`** (eq. `eq:effective-hamiltonian`):
`H̄_φ(t ξ) = t² H̄_φ(ξ)` for `t > 0`, for the real-valued `H̄_φ`. -/
lemma effHamiltonian_smul (φ : PlanarNorm) {t : ℝ} (ht : 0 < t) (ξ : Plane) :
    φ.effHamiltonian (t • ξ) = t ^ 2 * φ.effHamiltonian ξ := by
  unfold PlanarNorm.effHamiltonian
  rw [effHamiltonianE_smul φ ht, EReal.toReal_mul, EReal.toReal_coe]

end PlanarNorm

/-- **Step 1 of Lemma 4.4 holds**: `(1 - ε) w` is a viscosity subsolution of
`H̄_φ(Du) ≤ (1 - ε)² f`, by `IsViscositySubsolution.const_mul` and `PlanarNorm.effHamiltonian_smul`. -/
theorem lemma44ScalingStep_holds : Lemma44ScalingStep :=
  fun φ _ _ _ _ _ hε1 hw =>
    hw.const_mul (sub_pos.2 hε1) fun ξ => φ.effHamiltonian_smul (sub_pos.2 hε1) ξ

/-- **Step 2 of Lemma 4.4 holds** (strict comparison): `sub_le_of_isViscositySubsolution_of_lt`
with `H = H̄_φ`. -/
theorem lemma44StrictComparisonStep_holds : Lemma44StrictComparisonStep :=
  fun _ _ _ _ hU hUb hf hg hgf _ _ hw hv hsub hsup _ hc =>
    sub_le_of_isViscositySubsolution_of_lt hU hUb hf hg hgf hw hv hsub hsup hc

/-- **Lemma 4.4** (`lemma:comparison-principle`): the comparison
principle for `H̄_φ(Du) = f` in `U`. -/
theorem lemma44_comparison : Lemma44ComparisonStmt :=
  lemma44_of_steps lemma44ScalingStep_holds lemma44StrictComparisonStep_holds

end ParetoPeeling
