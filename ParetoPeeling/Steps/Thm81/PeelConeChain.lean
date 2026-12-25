import ParetoPeeling.Steps.Thm81.PeelingFiniteWitness
import ParetoPeeling.Steps.Thm81.ConeInterior

/-! Strict cone chains obtained by descending through peeling levels. -/

open Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

theorem strictCone_add_strictCone {d : ℕ} {i : Fin d} {s : Bool}
    {x y : Space d} (hx : x ∈ strictCone i s) (hy : y ∈ strictCone i s) :
    x + y ∈ strictCone i s := by
  have h := strictCone_add_linfCone (linfNorm_eq_signedCoord_of_strict hx).symm hy
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
  simpa using h

/-- Descending `m` levels in one signed cone yields `m` sampled points,
each in level `k`, ordered strictly away from the original query. -/
theorem exists_peel_strictCone_chain {d k m : ℕ} (i : Fin d) (s : Bool)
    (A : Set (Space d)) (x : Space d)
    (hx : x ∈ interior (peel linfNorm A (k + m))) :
    ∃ z : Fin m → Space d,
      (∀ j, z j ∈ A ∩ interior (peel linfNorm A k)) ∧
      (∀ j, z j - x ∈ strictCone i s) ∧
      (∀ j l, j < l → z l - z j ∈ strictCone i s) := by
  induction m generalizing x with
  | zero =>
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩
  | succ m ih =>
    have hx' : x ∈ interior (paretoHull linfNorm (A ∩ interior (peel linfNorm A (k + m)))) := by
      simpa [Nat.add_succ, peel] using hx
    obtain ⟨a, ha, hax⟩ := strict_witness_of_mem_interior_paretoHull hx' i s
    obtain ⟨z, hz, hza, horder⟩ := ih a ha.2
    refine ⟨Fin.cons a z, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun t => ?_) j
      · simpa using ⟨ha.1, interior_peel_antitone linfNorm A (Nat.le_add_right k m) ha.2⟩
      · simpa using hz t
    · intro j
      refine Fin.cases ?_ (fun t => ?_) j
      · simpa using hax
      · have h := strictCone_add_strictCone (hza t) hax
        have heq : (z t - a) + (a - x) = z t - x := by abel
        simpa [heq] using h
    · intro j l
      refine Fin.cases ?_ (fun j' => ?_) j
      · refine Fin.cases ?_ (fun l' => ?_) l
        · simp
        · intro _; simpa using hza l'
      · refine Fin.cases ?_ (fun l' => ?_) l
        · simp
        · intro hjl
          have hlt : j' < l' := by simpa using hjl
          simpa using horder j' l' hlt

/-- The finite-cloud upper bound by a cone chain above level `k` (T). -/
theorem height_toNat_le_add_coneLongestChain {d : ℕ} (i : Fin d) (s : Bool)
    {A : Set (Space d)} (hA : A.Finite) (x : Space d) (k : ℕ) :
    (height linfNorm A x).toNat ≤ k +
      (coneLongestChain (linfCone i s)
        {z | z ∈ A ∧ z - x ∈ linfCone i s ∧
          (k : ℕ∞) ≤ height linfNorm A z}).toNat := by
  let B : Set (Space d) := {z | z ∈ A ∧ z - x ∈ linfCone i s ∧
    (k : ℕ∞) ≤ height linfNorm A z}
  have hB : B.Finite := hA.subset (fun _ hz => hz.1)
  have htop : coneLongestChain (linfCone i s) B ≠ ⊤ := by
    rw [coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_ne_top_of_finite _ _ hB
  let h := (height linfNorm A x).toNat
  by_cases hk : h ≤ k
  · omega
  · let m := h - k
    have hm : 0 < m := by dsimp [m]; omega
    have hkm : k + m = h := by dsimp [m]; omega
    have hlevel : x ∈ interior (peel linfNorm A (k + m)) := by
      apply (mem_interior_peel_iff_le_height linfNorm A x (by omega)).2
      rw [hkm, ENat.coe_toNat (height_linf_ne_top i hA x)]
    obtain ⟨z, hz, hzx, horder⟩ := exists_peel_strictCone_chain i s A x hlevel
    have hstrict {v : Space d} (hv : v ∈ strictCone i s) :
        v ∈ interior (linfCone i s) := by
      apply mem_interior_linfCone_of_strict
      · simpa [signedCoord] using hv.1
      · simpa [signedCoord] using hv.2
    have hzB : ∀ j, z j ∈ B := by
      intro j
      refine ⟨(hz j).1, interior_subset (hstrict (hzx j)), ?_⟩
      by_cases hk0 : k = 0
      · simp [hk0]
      · exact (mem_interior_peel_iff_le_height linfNorm A (z j) (by omega)).1 (hz j).2
    have hchain := le_coneLongestChain_of_strict (linfCone i s) B
      (zero_not_mem_interior_linfCone i s) z hzB (fun j l hjl => hstrict (horder j l hjl))
    have hchain' : m ≤ (coneLongestChain (linfCone i s) B).toNat := by
      simpa using ENat.toNat_le_toNat hchain htop
    change h ≤ k + (coneLongestChain (linfCone i s) B).toNat
    omega

end ParetoPeeling.HigherDim
