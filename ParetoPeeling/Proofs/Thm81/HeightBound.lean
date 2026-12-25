import ParetoPeeling.Steps.Thm81.PeelConeChain

/-! # Theorem 8.1: the height bound (T)

The height bound (T) of the height lemma: for a finite set `A`, the
peeling height `u_A` is at most `k` plus the longest chain length of `A ∩ (x + K) ∩ {u_A ≥ k}`,
for every signed cone `K` of the family, every integer `k ≥ 0` and every point `x`. It is the
named input of the proof of the cone-gap lemma (`Thm81ConeGapAE`). -/

namespace ParetoPeeling.HigherDim

/-- The height bound (T): for every finite set `A`, every signed cone `K = linfCone i s`, every
integer `k ≥ 0` and every point `x`,
`u_A(x) ≤ k + ℓ_K (A ∩ (x + K) ∩ {u_A ≥ k})`, where `ℓ_K` is the longest `K`-chain length. -/
def Thm81HeightBound : Prop :=
  ∀ d : ℕ, ∀ A : Set (Space d), A.Finite → ∀ (ks : Fin d × Bool) (k : ℕ) (x : Space d),
    height linfNorm A x ≤ (k : ℕ∞) + coneLongestChain (linfCone ks.1 ks.2)
      {z | z ∈ A ∧ z - x ∈ linfCone ks.1 ks.2 ∧ (k : ℕ∞) ≤ height linfNorm A z}

/-- The height bound (T) holds: the finite-cloud bound `height_toNat_le_add_coneLongestChain`
(`Steps/Thm81/PeelConeChain.lean`), read in `ℕ∞`; both the height and the chain length are finite. -/
theorem thm81HeightBound_holds : Thm81HeightBound := by
  intro d A hA ks k x
  have hcast := height_toNat_le_add_coneLongestChain ks.1 ks.2 hA x k
  have hh : height linfNorm A x ≠ ⊤ := height_linf_ne_top ks.1 hA x
  have hB : {z | z ∈ A ∧ z - x ∈ linfCone ks.1 ks.2 ∧ (k : ℕ∞) ≤ height linfNorm A z}.Finite :=
    hA.subset fun _ hz => hz.1
  have hc : coneLongestChain (linfCone ks.1 ks.2)
      {z | z ∈ A ∧ z - x ∈ linfCone ks.1 ks.2 ∧ (k : ℕ∞) ≤ height linfNorm A z} ≠ ⊤ := by
    rw [coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_ne_top_of_finite _ _ hB
  calc height linfNorm A x
      = ((height linfNorm A x).toNat : ℕ∞) := (ENat.coe_toNat hh).symm
    _ ≤ ((k + (coneLongestChain (linfCone ks.1 ks.2)
          {z | z ∈ A ∧ z - x ∈ linfCone ks.1 ks.2 ∧ (k : ℕ∞) ≤ height linfNorm A z}).toNat :
            ℕ) : ℕ∞) := by
        exact_mod_cast hcast
    _ = (k : ℕ∞) + coneLongestChain (linfCone ks.1 ks.2)
          {z | z ∈ A ∧ z - x ∈ linfCone ks.1 ks.2 ∧ (k : ℕ∞) ≤ height linfNorm A z} := by
        rw [Nat.cast_add, ENat.coe_toNat hc]

end ParetoPeeling.HigherDim
