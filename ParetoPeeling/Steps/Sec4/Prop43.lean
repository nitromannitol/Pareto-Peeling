import ParetoPeeling.Steps.Sec4.Prop41
import ParetoPeeling.Proofs.Sec2.Durier

/-!
# Proposition 4.3: the localized comparison with `Q_p`-nondominated sorting (first step)

The proof of Proposition 4.3 (`prop:subsolution`) starts from the
bound eq. `eq:nds-upper-bound`, `u_n(0) ≤ n^{1/2} ψ(-εv) + ℓ^{Q_p}(X_{nf} ∩ A_n)`, obtained from the
dynamic programming principle. Its global form is proved here (`height_le_add_qndsDepth`): for finite `A`,
`p ∈ 𝒩*` and `L ∈ ℕ`,

  `u_A(x) ≤ L + s^{Q_p}_{A_L}(x)`,  `A_L = A ∩ int(E_L(A))` (the points of `A` of height at least `L`),

from the peel shift `E_{L+j}(A) = E_j(A_L)` (`peel_add_succ`) and Proposition 4.1 (`prop41`) applied to `A_L`.

Reported: the localization step of the printed proof ("assume `ψ` strictly
increasing ... and `u^*(z) ≤ ψ(z)` for all `z ∈ -Q_p`", whence `A_n ⊆ A ⊆ B(0, Cε)`) needs control of the heights
on the whole cone `-Q_p`, which a test function touching `u^*` from above only near `0` does not give; `A_L` may contain
points far from `0`. This step is not formalized here.
-/

namespace ParetoPeeling

/-- Peeling after `L` layers: `E_{L+j}(A) = E_j(A ∩ int E_L(A))` for `j ≥ 1`. -/
lemma peel_add_succ (φ : PlanarNorm) (A : Set Plane) (L : ℕ) :
    ∀ j : ℕ, peel φ A (L + (j + 1)) = peel φ (A ∩ interior (peel φ A L)) (j + 1)
  | 0 => by
      show peel φ A (L + 1) = peel φ (A ∩ interior (peel φ A L)) 1
      rw [peel_succ, peel_one]
  | j + 1 => by
      show peel φ A (L + (j + 1) + 1) = peel φ (A ∩ interior (peel φ A L)) (j + 1 + 1)
      rw [peel_succ, peel_succ, ← peel_add_succ φ A L j]
      congr 1
      ext x
      constructor
      · rintro ⟨hA, hx⟩
        exact ⟨⟨hA, interior_mono (peel_antitone φ A (by omega)) hx⟩, hx⟩
      · rintro ⟨⟨hA, -⟩, hx⟩
        exact ⟨hA, hx⟩

/-- `u_A(x) ≤ L + u_{A_L}(x)`, `A_L = A ∩ int E_L(A)`. -/
lemma height_le_add (φ : PlanarNorm) (A : Set Plane) (L : ℕ) (x : Plane) :
    height φ A x ≤ L + height φ (A ∩ interior (peel φ A L)) x := by
  unfold height
  have hsub : {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)} ⊆ Set.Icc 1 L ∪
      (fun j => L + j) '' {j : ℕ | 1 ≤ j ∧ x ∈ interior (peel φ (A ∩ interior (peel φ A L)) j)} := by
    rintro k ⟨hk1, hk⟩
    by_cases hkL : k ≤ L
    · exact Or.inl ⟨hk1, hkL⟩
    · right
      obtain ⟨j, rfl⟩ : ∃ j, k = L + (j + 1) := ⟨k - L - 1, by omega⟩
      refine ⟨j + 1, ⟨by omega, ?_⟩, rfl⟩
      rwa [← peel_add_succ]
  have hIcc : (Set.Icc 1 L).encard = L := by
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
    simp
  calc {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)}.encard
      ≤ (Set.Icc 1 L ∪ (fun j => L + j) ''
          {j : ℕ | 1 ≤ j ∧ x ∈ interior (peel φ (A ∩ interior (peel φ A L)) j)}).encard :=
        Set.encard_le_encard hsub
    _ ≤ (Set.Icc 1 L).encard + ((fun j => L + j) ''
          {j : ℕ | 1 ≤ j ∧ x ∈ interior (peel φ (A ∩ interior (peel φ A L)) j)}).encard :=
        Set.encard_union_le _ _
    _ = L + {j : ℕ | 1 ≤ j ∧ x ∈ interior (peel φ (A ∩ interior (peel φ A L)) j)}.encard := by
        rw [hIcc, Set.InjOn.encard_image (add_right_injective L).injOn]

/-- **Step of Proposition 4.3** (eq. `eq:nds-upper-bound`, global
form): for finite `A`, `p ∈ 𝒩*` and `L ∈ ℕ`, `u_A(x) ≤ L + s^{Q_p}_{A_L}(x)` with `A_L = A ∩ int(E_L(A))` and
`s^{Q_p}` the depth of `Q_p`-nondominated sorting (`qndsDepth`), by Proposition 4.1 applied to `A_L`. -/
theorem height_le_add_qndsDepth {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite) {p : Plane}
    (hp : p ∈ φ.cornerSet) (L : ℕ) (x : Plane) :
    height φ A x ≤ L + qndsDepth (φ.flatCone p) (A ∩ interior (peel φ A L)) x :=
  (height_le_add φ A L x).trans
    (add_le_add_right (prop41 thm21 φ _ (hA.subset Set.inter_subset_left) p hp x) _)

end ParetoPeeling
