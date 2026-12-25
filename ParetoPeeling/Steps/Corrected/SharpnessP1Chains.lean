import ParetoPeeling.Steps.Corrected.SharpnessStrictChain
import Mathlib.Data.Finset.Sort

/-! # Finite strict chains in sharpness constructions -/

open Set

namespace ParetoPeeling

open Prop43Refutation (openUR openLL)

/-- A finite strict northeast chain can be listed in strictly increasing
coordinate order, with no repetition and no omitted points. -/
theorem sharpnessP1_enumerate_chain {C : Set Plane} (hC : C.Finite)
    (hchain : IsStrictNortheastChain C) :
    ∃ a : ℕ → Plane,
      (∀ i, i < C.ncard → a i ∈ C) ∧
      (∀ i j, i < j → j < C.ncard → a j ∈ openUR (a i)) ∧
      (∀ x ∈ C, ∃ i < C.ncard, a i = x) := by
  classical
  have hinj : Function.Injective (fun x : C => (x : Plane) 0) := by
    intro x y heq
    apply Subtype.ext
    by_contra hne
    rcases hchain x x.property y y.property hne with h | h
    · exact (ne_of_lt h.1) heq
    · exact (ne_of_gt h.1) heq
  letI : LinearOrder C := LinearOrder.lift' (fun x : C => (x : Plane) 0) hinj
  letI : Fintype C := hC.fintype
  have hcard : Fintype.card C = C.ncard := Set.fintypeCard_eq_ncard C
  let e : Fin C.ncard ≃o C := Fintype.orderIsoFinOfCardEq C hcard
  let a : ℕ → Plane := fun i => if hi : i < C.ncard then (e ⟨i, hi⟩ : Plane) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [a, dif_pos hi] using (e ⟨i, hi⟩).property
  · intro i j hij hj
    have hi : i < C.ncard := lt_trans hij hj
    have hlt : (e ⟨i, hi⟩ : Plane) 0 < (e ⟨j, hj⟩ : Plane) 0 :=
      e.strictMono (Fin.mk_lt_mk.mpr hij)
    have hne : (e ⟨i, hi⟩ : Plane) ≠ (e ⟨j, hj⟩ : Plane) := by
      intro h
      exact (ne_of_lt hlt) (congrArg (fun z : Plane => z 0) h)
    rcases hchain _ (e ⟨i, hi⟩).property _ (e ⟨j, hj⟩).property hne with h | h
    · simpa only [a, dif_pos hi, dif_pos hj, openUR, Set.mem_setOf_eq] using h
    · exact False.elim ((not_lt_of_ge h.1.le) hlt)
  · intro x hx
    let k := e.symm ⟨x, hx⟩
    refine ⟨k, k.isLt, ?_⟩
    simp only [a, dif_pos k.isLt]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

/-- Two strict chains separated by a query point can be enumerated as one
strict chain, with the query between indices `C.ncard - 1` and `C.ncard`. -/
theorem sharpnessP1_concatenate_chains {C E : Set Plane} (x : Plane)
    (hC : C.Finite) (hE : E.Finite)
    (hc : IsStrictNortheastChain C) (he : IsStrictNortheastChain E)
    (hcx : C ⊆ openLL x) (hex : E ⊆ openUR x) :
    ∃ a : ℕ → Plane,
      (∀ i, i < C.ncard → a i ∈ C) ∧
      (∀ i, C.ncard ≤ i → i < C.ncard + E.ncard → a i ∈ E) ∧
      (∀ i j, i < j → j < C.ncard + E.ncard → a j ∈ openUR (a i)) ∧
      (∀ z ∈ C ∪ E, ∃ i < C.ncard + E.ncard, a i = z) := by
  obtain ⟨c, hc_mem, hc_ord, hc_all⟩ := sharpnessP1_enumerate_chain hC hc
  obtain ⟨e, he_mem, he_ord, he_all⟩ := sharpnessP1_enumerate_chain hE he
  let a : ℕ → Plane := fun i => if i < C.ncard then c i else e (i - C.ncard)
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [a, if_pos hi] using hc_mem i hi
  · intro i hi hi'
    have hs : i - C.ncard < E.ncard := by omega
    simpa only [a, if_neg (not_lt.mpr hi)] using he_mem _ hs
  · intro i j hij hj
    by_cases hji : j < C.ncard
    · have hii : i < C.ncard := lt_trans hij hji
      simpa only [a, if_pos hii, if_pos hji] using hc_ord i j hij hji
    · by_cases hii : i < C.ncard
      · have hx1 := hcx (hc_mem i hii)
        have hs : j - C.ncard < E.ncard := by omega
        have hx2 := hex (he_mem _ hs)
        have h := Prop43Refutation.openUR_trans hx1 hx2
        simpa only [a, if_pos hii, if_neg hji] using h
      · have hj' : j - C.ncard < E.ncard := by omega
        have hij' : i - C.ncard < j - C.ncard := by omega
        simpa only [a, if_neg hii, if_neg hji] using he_ord _ _ hij' hj'
  · intro z hz
    rcases hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := hc_all z hz
      exact ⟨i, by omega, by simp only [a, if_pos hi]⟩
    · obtain ⟨i, hi, rfl⟩ := he_all z hz
      refine ⟨C.ncard + i, by omega, ?_⟩
      simp only [a, show ¬ C.ncard + i < C.ncard by omega, if_false,
        Nat.add_sub_cancel_left]

/-- Two finite chains on opposite sides of a query give the two-support
lower bound when both sampled supports have sufficient height. -/
theorem sharpnessP1_two_chain_lower (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A C E : Set Plane} (hA : A.Finite) (hC : C.Finite) (hE : E.Finite)
    (hc : IsStrictNortheastChain C) (he : IsStrictNortheastChain E)
    (hCA : C ⊆ A) (hEA : E ⊆ A) (x bUL bLR : Plane) (M : ℕ)
    (hcx : C ⊆ openLL x) (hex : E ⊆ openUR x)
    (hcpos : 0 < C.ncard) (hepos : 0 < E.ncard)
    (hM : min C.ncard E.ncard ≤ M)
    (hbUL : bUL ∈ A) (hbLR : bLR ∈ A)
    (hUL : ∀ z ∈ C ∪ E, bUL ∈ Prop43Refutation.openUL z)
    (hLR : ∀ z ∈ C ∪ E, bLR ∈ Prop43Refutation.openLR z)
    (hULh : (M : ℕ∞) ≤ height ψ A bUL) (hLRh : (M : ℕ∞) ≤ height ψ A bLR)
    (hxUL : bUL ∈ Prop43Refutation.openUL x)
    (hxLR : bLR ∈ Prop43Refutation.openLR x) :
    ((min C.ncard E.ncard : ℕ) : ℕ∞) ≤ height ψ A x := by
  obtain ⟨a, haC, haE, hchain, _⟩ :=
    sharpnessP1_concatenate_chains x hC hE hc he hcx hex
  have hamem (i : ℕ) (hi : i < C.ncard + E.ncard) : a i ∈ C ∪ E := by
    by_cases h : i < C.ncard
    · exact Or.inl (haC i h)
    · exact Or.inr (haE i (Nat.le_of_not_gt h) hi)
  have hsub : C ∪ E ⊆ A := union_subset hCA hEA
  have hlast : a (C.ncard - 1) ∈ openLL x :=
    hcx (haC _ (by omega))
  have hfirst : a C.ncard ∈ openUR x :=
    hex (haE _ le_rfl (by omega))
  have h := sharpness_two_support_lower ψ p hp hflat hfacet hA a
    (C.ncard + E.ncard) M C.ncard x bUL bLR hcpos (by omega)
    (by simpa only [Nat.add_sub_cancel_left] using hM)
    (fun i hi => hsub (hamem i hi)) hchain hbUL hbLR
    (fun i hi => hUL _ (hamem i hi)) (fun i hi => hLR _ (hamem i hi))
    hULh hLRh hxUL hxLR hlast hfirst
  simpa only [Nat.add_sub_cancel_left] using h

/-- A finite strict-chain supremum is realized by a finite chain. -/
theorem sharpnessP1_exists_chain_of_le {A : Set Plane} (hA : A.Finite)
    (n : ℕ) (hn : (n : ℕ∞) ≤ strictNortheastLongestChain A) :
    ∃ C ⊆ A, IsStrictNortheastChain C ∧ C.Finite ∧ n ≤ C.ncard := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨∅, empty_subset _, fun _ h => False.elim h, finite_empty, Nat.zero_le _⟩
  · have hlt : ((n - 1 : ℕ) : ℕ∞) < strictNortheastLongestChain A := by
      apply lt_of_lt_of_le _ hn
      exact_mod_cast (show n - 1 < n by omega)
    unfold strictNortheastLongestChain at hlt
    simp only [lt_iSup_iff] at hlt
    obtain ⟨C, hCA, hchain, hlarge⟩ := hlt
    have hfin := hA.subset hCA
    have hlarge' : n - 1 < C.ncard := by
      rw [← hfin.cast_ncard_eq] at hlarge
      exact_mod_cast hlarge
    exact ⟨C, hCA, hchain, hfin, by omega⟩

/-- If both strict quadrant chain lengths exceed `n`, two sampled supports
of height at least `n` force height at least `n` at the query. -/
theorem sharpnessP1_chain_lengths_lower (ψ : PlanarNorm) (p : Plane)
    (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (x bUL bLR : Plane) (n : ℕ)
    (hsw : (n : ℕ∞) ≤ strictNortheastLongestChain (A ∩ openLL x))
    (hne : (n : ℕ∞) ≤ strictNortheastLongestChain (A ∩ openUR x))
    (hbUL : bUL ∈ A) (hbLR : bLR ∈ A)
    (hUL : ∀ z ∈ A ∩ (openLL x ∪ openUR x), bUL ∈ Prop43Refutation.openUL z)
    (hLR : ∀ z ∈ A ∩ (openLL x ∪ openUR x), bLR ∈ Prop43Refutation.openLR z)
    (hULh : (n : ℕ∞) ≤ height ψ A bUL) (hLRh : (n : ℕ∞) ≤ height ψ A bLR)
    (hxUL : bUL ∈ Prop43Refutation.openUL x)
    (hxLR : bLR ∈ Prop43Refutation.openLR x) :
    (n : ℕ∞) ≤ height ψ A x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact bot_le
  · obtain ⟨C, hCsub, hCchain, hCfin, hCn⟩ :=
      sharpnessP1_exists_chain_of_le (hA.subset inter_subset_left) n hsw
    obtain ⟨E, hEsub, hEchain, hEfin, hEn⟩ :=
      sharpnessP1_exists_chain_of_le (hA.subset inter_subset_left) n hne
    obtain ⟨C', hC'C, hC'card⟩ := Set.exists_subset_card_eq hCn
    obtain ⟨E', hE'E, hE'card⟩ := Set.exists_subset_card_eq hEn
    have hc' : IsStrictNortheastChain C' := by
      intro a ha b hb hab
      exact hCchain a (hC'C ha) b (hC'C hb) hab
    have he' : IsStrictNortheastChain E' := by
      intro a ha b hb hab
      exact hEchain a (hE'E ha) b (hE'E hb) hab
    have hcsub := hC'C.trans hCsub
    have hesub := hE'E.trans hEsub
    have hboth : C' ∪ E' ⊆ A ∩ (openLL x ∪ openUR x) := by
      rintro z (hz | hz)
      · exact ⟨(hcsub hz).1, Or.inl (hcsub hz).2⟩
      · exact ⟨(hesub hz).1, Or.inr (hesub hz).2⟩
    have hout := sharpnessP1_two_chain_lower ψ p hp hflat hfacet hA
      (hCfin.subset hC'C) (hEfin.subset hE'E) hc' he'
      (hcsub.trans inter_subset_left) (hesub.trans inter_subset_left) x bUL bLR n
      (hcsub.trans inter_subset_right) (hesub.trans inter_subset_right)
      (by simpa only [hC'card] using hn) (by simpa only [hE'card] using hn)
      (by simp only [hC'card, hE'card, min_self]; exact le_rfl) hbUL hbLR
      (fun z hz => hUL z (hboth hz)) (fun z hz => hLR z (hboth hz))
      hULh hLRh hxUL hxLR
    simpa only [hC'card, hE'card, min_self] using hout

/-- The two quadrant chain lengths, truncated by both support heights,
lower-bound the height at the query. -/
theorem sharpnessP1_chain_length_min_le_height (ψ : PlanarNorm) (p : Plane)
    (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (x bUL bLR : Plane)
    (hbUL : bUL ∈ A) (hbLR : bLR ∈ A)
    (hUL : ∀ z ∈ A ∩ (openLL x ∪ openUR x), bUL ∈ Prop43Refutation.openUL z)
    (hLR : ∀ z ∈ A ∩ (openLL x ∪ openUR x), bLR ∈ Prop43Refutation.openLR z)
    (hxUL : bUL ∈ Prop43Refutation.openUL x)
    (hxLR : bLR ∈ Prop43Refutation.openLR x) :
    min (min (strictNortheastLongestChain (A ∩ openLL x))
             (strictNortheastLongestChain (A ∩ openUR x)))
        (min (height ψ A bUL) (height ψ A bLR)) ≤ height ψ A x := by
  let s := min (min (strictNortheastLongestChain (A ∩ openLL x))
                    (strictNortheastLongestChain (A ∩ openUR x)))
               (min (height ψ A bUL) (height ψ A bLR))
  have hs1 : s ≤ strictNortheastLongestChain (A ∩ openLL x) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hs2 : s ≤ strictNortheastLongestChain (A ∩ openUR x) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hs3 : s ≤ height ψ A bUL := (min_le_right _ _).trans (min_le_left _ _)
  have hs4 : s ≤ height ψ A bLR := (min_le_right _ _).trans (min_le_right _ _)
  have hsfin : s ≠ ⊤ := ne_top_of_le_ne_top (height_ne_top hA bUL) hs3
  have hn : (s.toNat : ℕ∞) = s := ENat.coe_toNat hsfin
  apply le_trans (le_of_eq hn.symm)
  exact sharpnessP1_chain_lengths_lower ψ p hp hflat hfacet hA x bUL bLR s.toNat
    (hn ▸ hs1) (hn ▸ hs2) hbUL hbLR hUL hLR (hn ▸ hs3) (hn ▸ hs4) hxUL hxLR

end ParetoPeeling
