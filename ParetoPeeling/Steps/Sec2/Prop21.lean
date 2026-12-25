import ParetoPeeling.Statements.Section2
import ParetoPeeling.Infra.ParetoHull

/-! # Steps of the proof of Proposition 2.1 (`prop:dpp`, the dynamic programming principle)

The proof of Proposition 2.1 is split as follows. Write
`A_j = A ∩ int(E_j(A))` (`A_0 = A`; in Lean `A ∩ interior (peel φ A j)`, with `peel φ A 0 = ℝ²`), and
`𝓛` for the family of cones `{Q_p | p ∈ 𝒩*} ∪ {H_{q^⊥} | q ∈ ℰ}`. The two uses of Theorem 2.1, each for
the finite (hence compact) set `A_j` and `E_{j+1}(A) = 𝒫(A_j)`, are the steps:

* `Prop21Strict1Step` (eq. `eq:strict1`): if `x ∉ int(E_{j+1}(A))`, then `A_j ∩ (x + int(Q)) = ∅`
  for some `Q ∈ 𝓛` (some `Q = Q_p`, `p ∈ 𝒩*`, if `φ` is polyhedral);
* `Prop21CoverStep`: if `x ∈ int(E_{j+1}(A))`, then `A_j ∩ (x + int(Q)) ≠ ∅` for every
  `Q ∈ 𝓛`.

Both are proved from Theorem 2.1 (`prop21Strict1Step_of_thm21`, `prop21CoverStep_of_thm21`). The remaining
ingredients are proved in `ParetoPeeling.Infra.ParetoHull`: the cones of `𝓛` are convex (`isConvexCone_flatCone`, `isConvexCone_halfspace`), `int(Q) + int(Q) ⊆ int(Q)` (`IsConvexCone.mem_vadd_interior_trans`), the level sets of `u_A` (`mem_interior_peel_iff_le_height`),
and the finiteness of `u_A` for finite `A` (`height_le_ncard`, implicit).

* `prop21_of_steps`: the two steps give `Prop21DPPStmt`; the upper bound is
  `dpp_iSup_le_of_inter_eq_empty`, the lower bound is `height_le_dpp_iSup`;
* `prop21_of_thm21`: Theorem 2.1 (`Thm21DurierStmt`, cited: Durier-Michelot 1986, Durier 1987) gives
  `Prop21DPPStmt`.

The proof's displays take the supremum over `z ∈ A ∩ (x + int(Q))`, the statement
over `y ∈ x + int(Q)`; the argument bounds `u_A(z) + 1_A(z)` for every `z ∈ x + int(Q)`, which is
what is formalized. In the polyhedral case the minimum of eq. `eq:polyhedral-dpp` is attained at the cone
`Q_p` given by `Prop21Strict1Step`.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- **Step of Proposition 2.1** (eq. `eq:strict1`): for finite
`A`, if `x ∉ int(E_{j+1}(A))`, there is `Q ∈ 𝓛` with `A_j ∩ (x + int(Q)) = ∅`, where `A_j = A ∩ int(E_j(A))`;
if `φ` is polyhedral, there is such a `Q = Q_p` with `p ∈ 𝒩*`. (Theorem 2.1 for the compact set `A_j`.) -/
def Prop21Strict1Step : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ (j : ℕ) (x : Plane),
    x ∉ interior (peel φ A (j + 1)) →
      ((∃ p ∈ φ.cornerSet, A ∩ interior (peel φ A j) ∩ (x +ᵥ interior (φ.flatCone p)) = ∅) ∨
        (∃ q ∈ φ.extremeSet,
          A ∩ interior (peel φ A j) ∩ (x +ᵥ interior (halfspace (perp q))) = ∅)) ∧
      (φ.IsPolyhedral →
        ∃ p ∈ φ.cornerSet, A ∩ interior (peel φ A j) ∩ (x +ᵥ interior (φ.flatCone p)) = ∅)

/-- **Step of Proposition 2.1** ("there is `z' ∈ A_j ∩ (z + int(Q))`",
and "there is `z ∈ A_{j-1} ∩ (x + int(Q))`"): for finite `A`, if `x ∈ int(E_{j+1}(A))`, then
`A_j ∩ (x + int(Q)) ≠ ∅` for every `Q ∈ 𝓛`. (Theorem 2.1 for the compact set `A_j`.) -/
def Prop21CoverStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ (j : ℕ) (x : Plane),
    x ∈ interior (peel φ A (j + 1)) →
      (∀ p ∈ φ.cornerSet,
        (A ∩ interior (peel φ A j) ∩ (x +ᵥ interior (φ.flatCone p))).Nonempty) ∧
      (∀ q ∈ φ.extremeSet,
        (A ∩ interior (peel φ A j) ∩ (x +ᵥ interior (halfspace (perp q)))).Nonempty)

variable {φ : PlanarNorm} {A : Set Plane}

/-- A point of `A` at height `j` lies in `A_j = A ∩ int(E_j(A))`. -/
lemma mem_inter_interior_peel_of_height_eq {y : Plane} {j : ℕ} (hy : y ∈ A)
    (hj : height φ A y = j) : y ∈ A ∩ interior (peel φ A j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simpa using hy
  · exact ⟨hy, (mem_interior_peel_iff_le_height A y hpos).mpr hj.ge⟩

/-- **Upper bound**: if `Q` is a convex cone,
`A_j ∩ (x + int(Q)) = ∅` (eq. `eq:strict1`), and `A_j ∩ (z + int(Q)) ≠ ∅` for every `z ∈ int(E_{j+1}(A))`, then
`u_A(y) + 1_A(y) ≤ j` for every `y ∈ x + int(Q)`. -/
lemma dpp_iSup_le_of_inter_eq_empty (hA : A.Finite) {Q : Set Plane} (hQ : IsConvexCone Q) {x : Plane}
    {j : ℕ} (hcov : ∀ z ∈ interior (peel φ A (j + 1)),
      (A ∩ interior (peel φ A j) ∩ (z +ᵥ interior Q)).Nonempty)
    (hempty : A ∩ interior (peel φ A j) ∩ (x +ᵥ interior Q) = ∅) :
    (⨆ y ∈ x +ᵥ interior Q, (height φ A y + A.indicator (fun _ => (1 : ℕ∞)) y)) ≤ j := by
  refine iSup₂_le fun y hy => ?_
  obtain ⟨k, hky⟩ : ∃ k : ℕ, height φ A y = k := ⟨_, (natCast_toNat_height hA y).symm⟩
  -- `u_A(y) ≥ j + 1` is impossible: there would be `z' ∈ A_j ∩ (y + int Q) ⊆ A_j ∩ (x + int Q)`
  have hkj : k ≤ j := by
    by_contra hlt
    have hy' : y ∈ interior (peel φ A (j + 1)) := by
      rw [mem_interior_peel_iff_le_height A y (Nat.succ_pos j), hky]
      exact_mod_cast (not_le.mp hlt)
    obtain ⟨z', hz'A, hz'y⟩ := hcov y hy'
    have : z' ∈ A ∩ interior (peel φ A j) ∩ (x +ᵥ interior Q) :=
      ⟨hz'A, hQ.mem_vadd_interior_trans hy hz'y⟩
    rw [hempty] at this
    exact this
  by_cases hyA : y ∈ A
  · -- `u_A(y) = j` and `y ∈ A` is impossible: `y ∈ A_j ∩ (x + int Q)`
    have hkj' : k < j := by
      refine lt_of_le_of_ne hkj fun hkj' => ?_
      have : y ∈ A ∩ interior (peel φ A j) ∩ (x +ᵥ interior Q) :=
        ⟨mem_inter_interior_peel_of_height_eq hyA (hky.trans (by rw [hkj'])), hy⟩
      rw [hempty] at this
      exact this
    rw [Set.indicator_of_mem hyA, hky]
    exact_mod_cast hkj'
  · rw [Set.indicator_of_notMem hyA, add_zero, hky]
    exact_mod_cast hkj

/-- **Lower bound**: if `A_j ∩ (x + int(Q)) ≠ ∅` whenever
`x ∈ int(E_{j+1}(A))`, then `u_A(x) ≤ sup_{y ∈ x + int(Q)} u_A(y) + 1_A(y)`. -/
lemma height_le_dpp_iSup (hA : A.Finite) {Q : Set Plane} {x : Plane}
    (hcov : ∀ j : ℕ, x ∈ interior (peel φ A (j + 1)) →
      (A ∩ interior (peel φ A j) ∩ (x +ᵥ interior Q)).Nonempty) :
    height φ A x ≤ ⨆ y ∈ x +ᵥ interior Q, (height φ A y + A.indicator (fun _ => (1 : ℕ∞)) y) := by
  obtain ⟨j, hjx⟩ : ∃ j : ℕ, height φ A x = j := ⟨_, (natCast_toNat_height hA x).symm⟩
  rw [hjx]
  rcases j with _ | i
  · rw [Nat.cast_zero]
    exact zero_le
  have hx : x ∈ interior (peel φ A (i + 1)) := by
    rw [mem_interior_peel_iff_le_height A x (Nat.succ_pos i), hjx]
  obtain ⟨z, ⟨hzA, hzint⟩, hzx⟩ := hcov i hx
  refine le_iSup₂_of_le z hzx ?_
  rw [Set.indicator_of_mem hzA]
  have hzi : (i : ℕ∞) ≤ height φ A z := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp
    · exact (mem_interior_peel_iff_le_height A z hipos).mp hzint
  calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; ring
    _ ≤ height φ A z + 1 := by gcongr

/-- **Proposition 2.1 from its steps**: `Prop21Strict1Step` and `Prop21CoverStep` give the dynamic programming
principle `Prop21DPPStmt`. -/
theorem prop21_of_steps (hstrict : Prop21Strict1Step) (hcover : Prop21CoverStep) : Prop21DPPStmt := by
  intro φ A hA
  have hcovp : ∀ p ∈ φ.cornerSet, ∀ (j : ℕ) (z : Plane), z ∈ interior (peel φ A (j + 1)) →
      (A ∩ interior (peel φ A j) ∩ (z +ᵥ interior (φ.flatCone p))).Nonempty :=
    fun p hp j z hz => (hcover φ A hA j z hz).1 p hp
  have hcovq : ∀ q ∈ φ.extremeSet, ∀ (j : ℕ) (z : Plane), z ∈ interior (peel φ A (j + 1)) →
      (A ∩ interior (peel φ A j) ∩ (z +ᵥ interior (halfspace (perp q)))).Nonempty :=
    fun q hq j z hz => (hcover φ A hA j z hz).2 q hq
  -- `x ∉ int(E_{j+1}(A))` for `j = u_A(x)`
  have hnot : ∀ x : Plane, x ∉ interior (peel φ A ((height φ A x).toNat + 1)) := by
    intro x hx
    rw [mem_interior_peel_iff_le_height A x (Nat.succ_pos _)] at hx
    have h := (natCast_toNat_height (φ := φ) hA x).symm
    rw [h] at hx
    exact absurd (by exact_mod_cast hx) (Nat.not_succ_le_self _)
  have hval : ∀ x : Plane, height φ A x = ((height φ A x).toNat : ℕ∞) :=
    fun x => (natCast_toNat_height (φ := φ) hA x).symm
  refine ⟨fun x => le_antisymm ?_ ?_, fun hpoly x => ?_⟩
  · -- lower bound
    refine le_min (le_iInf₂ fun p hp => ?_) (le_iInf₂ fun q hq => ?_)
    · exact height_le_dpp_iSup hA fun j hx => hcovp p hp j x hx
    · exact height_le_dpp_iSup hA fun j hx => hcovq q hq j x hx
  · -- upper bound
    rw [hval x]
    rcases (hstrict φ A hA _ x (hnot x)).1 with ⟨p, hp, he⟩ | ⟨q, hq, he⟩
    · exact (min_le_left _ _).trans ((iInf₂_le p hp).trans
        (dpp_iSup_le_of_inter_eq_empty hA (isConvexCone_flatCone φ p) (hcovp p hp _) he))
    · exact (min_le_right _ _).trans ((iInf₂_le q hq).trans
        (dpp_iSup_le_of_inter_eq_empty hA (isConvexCone_halfspace (perp q)) (hcovq q hq _) he))
  · -- polyhedral case, eq. `eq:polyhedral-dpp`: the minimum is attained at the cone of eq. `eq:strict1`
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp, he⟩ := (hstrict φ A hA _ x (hnot x)).2 hpoly
      refine ⟨p, hp, le_antisymm ?_ (height_le_dpp_iSup hA fun j hx => hcovp p hp j x hx)⟩
      rw [hval x]
      exact dpp_iSup_le_of_inter_eq_empty hA (isConvexCone_flatCone φ p) (hcovp p hp _) he
    · rintro _ ⟨p, hp, rfl⟩
      exact height_le_dpp_iSup hA fun j hx => hcovp p hp j x hx

/-- `Prop21Strict1Step` from Theorem 2.1, applied to the compact set `A_j` (`E_{j+1}(A) = 𝒫(A_j)`). -/
theorem prop21Strict1Step_of_thm21 (hdur : Thm21DurierStmt) : Prop21Strict1Step := by
  intro φ A hA j x hx
  have hK : IsCompact (A ∩ interior (peel φ A j)) := (hA.subset Set.inter_subset_left).isCompact
  rw [peel_succ] at hx
  obtain ⟨h1, h2⟩ := hdur φ _ hK
  refine ⟨?_, fun hpoly => ?_⟩
  · have h := mt (h1 x).mpr hx
    rw [not_and_or] at h
    push Not at h
    exact h
  · have h := mt (h2 hpoly x).mpr hx
    push Not at h
    exact h

/-- `Prop21CoverStep` from Theorem 2.1, applied to the compact set `A_j` (`E_{j+1}(A) = 𝒫(A_j)`). -/
theorem prop21CoverStep_of_thm21 (hdur : Thm21DurierStmt) : Prop21CoverStep := by
  intro φ A hA j x hx
  have hK : IsCompact (A ∩ interior (peel φ A j)) := (hA.subset Set.inter_subset_left).isCompact
  rw [peel_succ] at hx
  obtain ⟨hp, hq⟩ := ((hdur φ _ hK).1 x).mp hx
  exact ⟨fun p hp' => Set.nonempty_iff_ne_empty.mpr (hp p hp'),
    fun q hq' => Set.nonempty_iff_ne_empty.mpr (hq q hq')⟩

/-- **Proposition 2.1** (`prop:dpp`) from Theorem 2.1 (`Thm21DurierStmt`, cited: Durier-Michelot 1986, Remark 2.1
and Theorem 4.1, with Durier 1987, Proposition 2.5). -/
theorem prop21_of_thm21 (hdur : Thm21DurierStmt) : Prop21DPPStmt :=
  prop21_of_steps (prop21Strict1Step_of_thm21 hdur) (prop21CoverStep_of_thm21 hdur)

end ParetoPeeling
