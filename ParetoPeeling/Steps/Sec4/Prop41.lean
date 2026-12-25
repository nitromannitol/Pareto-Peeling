import ParetoPeeling.Statements.Section4
import ParetoPeeling.Steps.Sec2.Prop21
import ParetoPeeling.Proofs.Sec4.Height

/-! # Proposition 4.1 (`prop:compare_to_nds`): `u_A ≤ s_A^{Q_p}`.

**Route.** The printed proof shows `{s_A ≤ k} ⊆ {u_A ≤ k}` by induction on `k`, using the dynamic programming
principle `eq:nds-dpp` for `s_A` (asserted without proof) and Theorem 2.1 at `-p` together with
eq. `eq:negation-thing`. Here the induction runs on the equivalent inclusions
`int(E_k(A)) ⊆ int(S_k^{Q_p}(A))` (`{u_A ≥ k} ⊆ {s_A ≥ k}`) and uses the same two ingredients, but the definition
`S_{k+1}^{Q}(A) = 𝒟^{Q}(A ∩ int(S_k^{Q}(A)))` in place of `eq:nds-dpp`:

* `Prop41ConeCoverStep` (Theorem 2.1 for the finite set `A_j = A ∩ int(E_j(A))` at `-p ∈ 𝒩*`, and
  `A_j ∩ (x + int(Q_{-p})) = A_j ∩ (x - int(Q_p))`): every `x ∈ int(E_{j+1}(A))` lies in `a + int(Q_p)` for some
  `a ∈ A ∩ int(E_j(A))`. This is the only use of Theorem 2.1, in the direction
  `x ∈ int(𝒫(A_j)) ⇒ A_j ∩ (x + int(Q_{-p})) ≠ ∅` (`Prop21CoverStep`).
* the induction (`interior_peel_subset_interior_qndsHull`): if `a ∈ A ∩ int(E_j(A)) ⊆ A ∩ int(S_j^{Q_p}(A))`
  then the open set `a + int(Q_p)` is `Q_p`-dominated by `a`, hence lies in `S_{j+1}^{Q_p}(A)`.

The printed claim `u_A(x) = u_A(y) + 1` is not needed; only `≤` is
justified.

* `prop41_of_steps : Prop41ConeCoverStep → Prop41CompareToNDSStmt`;
* `prop41ConeCoverStep_of_prop21CoverStep`, `prop41ConeCoverStep_of_thm21`;
* `prop41 : Thm21DurierStmt → Prop41CompareToNDSStmt` (Theorem 2.1 is cited: Durier-Michelot 1986, Durier 1987).
-/

open scoped Pointwise

namespace ParetoPeeling

/-- **Step of Proposition 4.1** (Theorem 2.1 applied at
`-p ∈ 𝒩*` to the finite set `A_j = A ∩ int(E_j(A))`, with `Q_{-p} = -Q_p`, eq. `eq:negation-thing`): for finite `A`
and `p ∈ 𝒩*`, every `x ∈ int(E_{j+1}(A))` satisfies `x - a ∈ int(Q_p)` for some `a ∈ A ∩ int(E_j(A))`. -/
def Prop41ConeCoverStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ p ∈ φ.cornerSet, ∀ (j : ℕ) (x : Plane),
    x ∈ interior (peel φ A (j + 1)) → ∃ a ∈ A ∩ interior (peel φ A j), x - a ∈ interior (φ.flatCone p)

/-- **Proposition 4.1** (`prop:compare_to_nds`) from its step: `int(E_k(A)) ⊆ int(S_k^{Q_p}(A))` for every `k` by
induction (`interior_peel_subset_interior_qndsHull`), hence `u_A ≤ s_A^{Q_p}`. -/
theorem prop41_of_steps (hcov : Prop41ConeCoverStep) : Prop41CompareToNDSStmt := by
  intro φ A hA p hp x
  exact height_le_qndsDepth_of_interior_subset
    (fun k _ => interior_peel_subset_interior_qndsHull (hcov φ A hA p hp) k) x

/-- `-int(S) = int(-S)` in `ℝ²` (negation is a homeomorphism). -/
lemma neg_mem_interior_of_mem_interior_neg {S : Set Plane} {z : Plane} (hz : z ∈ interior (-S)) :
    -z ∈ interior S := by
  have h := (Homeomorph.neg Plane).preimage_interior S
  have hpre : (Homeomorph.neg Plane) ⁻¹' S = -S := rfl
  rw [hpre] at h
  rw [← h] at hz
  exact hz

/-- `Prop41ConeCoverStep` from `Prop21CoverStep` (Theorem 2.1 for `A_j`) at `-p ∈ 𝒩*` (`neg_mem_cornerSet_iff`)
and `Q_{-p} = -Q_p` (`PlanarNorm.flatCone_neg`, eq. `eq:negation-thing`). -/
theorem prop41ConeCoverStep_of_prop21CoverStep (hcover : Prop21CoverStep) : Prop41ConeCoverStep := by
  intro φ A hA p hp j x hx
  have hnp : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
  obtain ⟨a, ha, hax⟩ := (hcover φ A hA j x hx).1 (-p) hnp
  rw [PlanarNorm.flatCone_neg, mem_vadd_set_iff_sub_mem] at hax
  refine ⟨a, ha, ?_⟩
  simpa using neg_mem_interior_of_mem_interior_neg hax

/-- `Prop41ConeCoverStep` from Theorem 2.1 (`Thm21DurierStmt`, cited). -/
theorem prop41ConeCoverStep_of_thm21 (hdur : Thm21DurierStmt) : Prop41ConeCoverStep :=
  prop41ConeCoverStep_of_prop21CoverStep (prop21CoverStep_of_thm21 hdur)

/-- **Proposition 4.1** (`prop:compare_to_nds`): for finite `A` and
`p ∈ 𝒩*`, `u_A ≤ s_A^{Q_p}` in `ℝ²`, from Theorem 2.1 (`Thm21DurierStmt`, cited: Durier-Michelot 1986, Durier
1987), used only in the direction `x ∈ int(𝒫(A_j)) ⇒ A_j ∩ (x + int(Q_{-p})) ≠ ∅`. -/
theorem prop41 (hdur : Thm21DurierStmt) : Prop41CompareToNDSStmt :=
  prop41_of_steps (prop41ConeCoverStep_of_thm21 hdur)

end ParetoPeeling
