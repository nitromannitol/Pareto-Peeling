import ParetoPeeling.Steps.Thm81.ActiveConeRescaledGrowth
import ParetoPeeling.Steps.Thm81.StrictChains

/-! Enumerating an active cone chain from a prescribed query. -/

open Set

namespace ParetoPeeling.HigherDim

/-- A finite strict cone chain whose points lie ahead of the query can be
enumerated from that query, with all intermediate points in the neighborhood. -/
theorem exists_active_cone_chain_from_fin {d m : ℕ} (active : Fin d × Bool)
    {A N : Set (Space d)} {y : Space d} (hy : y ∈ N)
    (x : Fin m → Space d) (hxA : ∀ i, x i ∈ A) (hxN : ∀ i, x i ∈ N)
    (hfirst : ∀ i, x i - y ∈ strictCone active.1 active.2)
    (horder : ∀ i j, i < j → x j - x i ∈ strictCone active.1 active.2) :
    ∃ z : ℕ → Space d, z 0 = y ∧
      (∀ t < m, z t ∈ N) ∧
      (∀ t < m, z (t + 1) ∈ A ∧
        z (t + 1) - z t ∈ strictCone active.1 active.2) ∧
      (0 < m → ∃ i, z m = x i) := by
  let f : ℕ → Space d := fun t => if ht : t < m then x ⟨t, ht⟩ else y
  let z : ℕ → Space d := fun t => Nat.rec y (fun t _ => f t) t
  have hz0 : z 0 = y := rfl
  have hzs (t : ℕ) : z (t + 1) = f t := by rfl
  refine ⟨z, hz0, ?_, ?_, ?_⟩
  · intro t ht
    cases t with
    | zero => simpa [hz0] using hy
    | succ t =>
      rw [hzs]
      simpa [f, show t < m by omega] using hxN ⟨t, by omega⟩
  · intro t ht
    have ht' : t < m := ht
    have hf : f t = x ⟨t, ht'⟩ := by simp [f, ht']
    constructor
    · rw [hzs, hf]
      exact hxA ⟨t, ht'⟩
    · cases t with
      | zero =>
        rw [hzs, hz0, hf]
        exact hfirst ⟨0, ht'⟩
      | succ t =>
        rw [hzs, hzs, hf]
        have hp : t < m := by omega
        have hfp : f t = x ⟨t, hp⟩ := by simp [f, hp]
        rw [hfp]
        exact horder ⟨t, hp⟩ ⟨t + 1, ht'⟩ (by simp)
  · intro hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have ht : t < t + 1 := by omega
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [hzs]
    simp [f]

/-- A nonempty finite strict chain in the active cone supplies the rescaled
height increment when its points share a baseline and the remaining cones
have high witnesses. -/
theorem rescaledHeight_ge_of_active_cone_fin_chain {d m : ℕ}
    (active : Fin d × Bool) {n : ℕ} (hn : 0 < n)
    {A N : Set (Space d)} (hA : A.Finite) {y : Space d} (hy : y ∈ N)
    (hm : 0 < m) (x : Fin m → Space d) (hxA : ∀ i, x i ∈ A)
    (hxN : ∀ i, x i ∈ N)
    (hfirst : ∀ i, x i - y ∈ strictCone active.1 active.2)
    (horder : ∀ i j, i < j → x j - x i ∈ strictCone active.1 active.2)
    (k cap : ℕ)
    (hbase : ∀ i, (n : ℝ) ^ (-(1 / (d : ℝ))) * k ≤
      rescaledHeight linfNorm n A (x i))
    (hwitness : ∀ ks : Fin d × Bool, ks ≠ active → ∃ w ∈ A,
      (n : ℝ) ^ (-(1 / (d : ℝ))) * cap ≤ rescaledHeight linfNorm n A w ∧
      ∀ z ∈ N, w - z ∈ strictCone ks.1 ks.2) :
    min ((n : ℝ) ^ (-(1 / (d : ℝ))) * (k + m))
      ((n : ℝ) ^ (-(1 / (d : ℝ))) * cap) ≤ rescaledHeight linfNorm n A y := by
  obtain ⟨z, hz0, hzN, hzchain, hzend⟩ :=
    exists_active_cone_chain_from_fin active hy x hxA hxN hfirst horder
  obtain ⟨i, hi⟩ := hzend hm
  have hb : (n : ℝ) ^ (-(1 / (d : ℝ))) * k ≤ rescaledHeight linfNorm n A (z m) := by
    rw [hi]
    exact hbase i
  have h := rescaledHeight_ge_of_active_cone_chain active hn hA z k cap m hb hzchain
    (by
      intro t ht ks hks
      obtain ⟨w, hwA, hwlevel, hwcone⟩ := hwitness ks hks
      exact ⟨w, hwA, hwlevel, hwcone (z t) (hzN t ht)⟩)
  simpa only [hz0] using h

end ParetoPeeling.HigherDim
