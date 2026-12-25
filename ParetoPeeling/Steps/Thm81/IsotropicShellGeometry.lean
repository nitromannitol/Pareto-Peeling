import ParetoPeeling.Steps.Thm81.OrderedShellGrowth
import ParetoPeeling.Proofs.Thm81.ComparisonDecrease

/-! Strict witness geometry for occupied isotropic shell cells. -/

open Set

namespace ParetoPeeling.HigherDim

/-- A point near a signed coordinate vertex supplies a strict cone witness
for every point in a sufficiently smaller thickened cross-polytope. -/
theorem strictCone_of_cross_bounds {d : ℕ} (i : Fin d) (s : Bool)
    {x y : Space d} {r R ε : ℝ}
    (hx : |x i| ≤ r + ε)
    (hpair : ∀ j, j ≠ i → |x i| + |x j| ≤ r + 2 * ε)
    (hy : R - ε ≤ signedCoord i s y)
    (hyother : ∀ j, j ≠ i → |y j| ≤ ε)
    (hgap : r + 4 * ε < R) (hε : 0 ≤ ε) :
    y - x ∈ strictCone i s := by
  have hsx : signedCoord i s x ≤ |x i| := by
    cases s <;> simp only [signedCoord, Bool.false_eq_true, ↓reduceIte]
    · exact neg_le_abs _
    · exact le_abs_self _
  refine ⟨?_, fun j hj => ?_⟩
  · rw [signedCoord_sub]
    linarith
  · have habs : |(y - x) j| ≤ |y j| + |x j| := by
      simpa [PiLp.sub_apply] using abs_sub (y j) (x j)
    have hjx := hpair j hj
    have hjy := hyother j hj
    rw [signedCoord_sub]
    linarith

/-- Every point within `ε` in each coordinate of a signed coordinate
vertex of radius `r` lies in the corresponding thickened cross-polytope. -/
theorem cross_bounds_of_near_signed_vertex {d : ℕ} (k : Fin d) (s : Bool)
    {x : Space d} {r ε : ℝ} (hr : 0 ≤ r)
    (hnear : ∀ j, |x j - r * (if j = k then boolSgn s else 0)| ≤ ε) :
    (∀ i, |x i| ≤ r + ε) ∧
      ∀ i j, i ≠ j → |x i| + |x j| ≤ r + 2 * ε := by
  have hb (j : Fin d) : |x j| ≤
      |r * (if j = k then boolSgn s else 0)| + ε := by
    have h := abs_add_le (x j - r * (if j = k then boolSgn s else 0))
      (r * (if j = k then boolSgn s else 0))
    have heq : x j - r * (if j = k then boolSgn s else 0) +
        r * (if j = k then boolSgn s else 0) = x j := by ring
    rw [heq] at h
    linarith [hnear j]
  have hsign : |boolSgn s| = 1 := by cases s <;> norm_num [boolSgn]
  have hvertex (j : Fin d) : |r * (if j = k then boolSgn s else 0)| =
      if j = k then r else 0 := by
    split_ifs <;> simp [abs_mul, abs_of_nonneg hr, hsign]
  have hc (j : Fin d) : |x j| ≤ (if j = k then r else 0) + ε := by
    rw [← hvertex j]
    exact hb j
  constructor
  · intro j
    have h := hc j
    split_ifs at h <;> linarith
  · intro i j hij
    have hi := hc i
    have hj := hc j
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp only [hik, hjk, ↓reduceIte] at hi hj
    · exact (hij (hik.trans hjk.symm)).elim
    · subst i; linarith
    · subst j; linarith
    · linarith

/-- Separated isotropic vertex cells give strict witnesses in their signed
coordinate cone, uniformly over the inner and outer cells. -/
theorem strictCone_of_near_signed_vertices {d : ℕ} (i k : Fin d) (s t : Bool)
    {x y : Space d} {r R ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hgap : r + 4 * ε < R)
    (hx : ∀ j, |x j - r * (if j = k then boolSgn t else 0)| ≤ ε)
    (hy : ∀ j, |y j - R * (if j = i then boolSgn s else 0)| ≤ ε) :
    y - x ∈ strictCone i s := by
  obtain ⟨hxcoord, hxpair⟩ := cross_bounds_of_near_signed_vertex k t hr hx
  apply strictCone_of_cross_bounds i s (hxcoord i) (fun j hj => hxpair i j hj.symm) ?_ ?_ hgap hε
  · have hyi := hy i
    simp only [ite_true] at hyi
    have h := (abs_le.mp hyi)
    cases s <;> simp only [signedCoord, boolSgn, Bool.false_eq_true, ↓reduceIte] at * <;> linarith
  · intro j hj
    have hyj := hy j
    simpa [hj] using hyj

/-- A coordinate box around an isotropic signed shell vertex. -/
def isotropicShellCell {d : ℕ} (h ε : ℝ) (n : ℕ) (i : Fin d) (s : Bool) :
    Set (Space d) :=
  {x | ∀ j, |x j - (((n : ℝ) + 1) * h) *
    (if j = i then boolSgn s else 0)| ≤ ε}

/-- The union of the `2d` coordinate-vertex cells on one shell. -/
def isotropicShell {d : ℕ} (h ε : ℝ) (n : ℕ) : Set (Space d) :=
  ⋃ i : Fin d, ⋃ s : Bool, isotropicShellCell h ε n i s

/-- Occupied isotropic vertex cells on outer shells supply every strict
signed-cone witness required by the peeling shell induction. -/
theorem isotropicShell_witnesses {d : ℕ} {A : Set (Space d)} {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h)
    {ℓ j : ℕ} (hjl : ℓ < j)
    (hocc : ∀ i s, (A ∩ isotropicShellCell h ε j i s).Nonempty)
    {x : Space d} (hx : x ∈ isotropicShell h ε ℓ) :
    Thm81.HasStrictSignedConeWitnesses (A ∩ isotropicShell h ε j) x := by
  obtain ⟨k, t, hx⟩ : ∃ k t, x ∈ isotropicShellCell h ε ℓ k t := by
    simpa [isotropicShell] using hx
  have hrad : ((ℓ : ℝ) + 1) * h + 4 * ε < ((j : ℝ) + 1) * h := by
    have hdiff : (ℓ : ℝ) + 1 ≤ j := by exact_mod_cast hjl
    nlinarith
  have hstrict (i : Fin d) (s : Bool) :
      ∃ y ∈ A ∩ isotropicShell h ε j, y - x ∈ strictCone i s := by
    obtain ⟨y, hyA, hycell⟩ := hocc i s
    refine ⟨y, ⟨hyA, ?_⟩, ?_⟩
    · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨s, hycell⟩⟩
    · exact strictCone_of_near_signed_vertices i k s t (by positivity) hε hrad hx hycell
  intro i
  obtain ⟨yp, hyp, hpos⟩ := hstrict i true
  obtain ⟨yn, hyn, hneg⟩ := hstrict i false
  exact ⟨⟨yp, hyp, by simpa [strictCone, signedCoord] using hpos⟩,
    ⟨yn, hyn, by simpa [strictCone, signedCoord] using hneg⟩⟩

/-- Every point in the central coordinate box sees strict witnesses in
each fully occupied isotropic shell. -/
theorem isotropicShell_central_witnesses {d : ℕ} {A : Set (Space d)} {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (j : ℕ)
    (hocc : ∀ i s, (A ∩ isotropicShellCell h ε j i s).Nonempty)
    {x : Space d} (hx : ∀ i, |x i| ≤ ε) :
    Thm81.HasStrictSignedConeWitnesses (A ∩ isotropicShell h ε j) x := by
  have hrad : (0 : ℝ) + 4 * ε < ((j : ℝ) + 1) * h := by
    have hj : (0 : ℝ) ≤ j := by positivity
    nlinarith
  have hstrict (i : Fin d) (s : Bool) :
      ∃ y ∈ A ∩ isotropicShell h ε j, y - x ∈ strictCone i s := by
    obtain ⟨y, hyA, hycell⟩ := hocc i s
    refine ⟨y, ⟨hyA, ?_⟩, ?_⟩
    · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨s, hycell⟩⟩
    · apply strictCone_of_near_signed_vertices i i s s (by norm_num) hε hrad
      · simpa using hx
      · exact hycell
  intro i
  obtain ⟨yp, hyp, hpos⟩ := hstrict i true
  obtain ⟨yn, hyn, hneg⟩ := hstrict i false
  exact ⟨⟨yp, hyp, by simpa [strictCone, signedCoord] using hpos⟩,
    ⟨yn, hyn, by simpa [strictCone, signedCoord] using hneg⟩⟩

/-- Shells separated from the origin supply witnesses on a central box
whose radius may exceed the shell-cell radius. -/
theorem isotropicShell_box_witnesses {d : ℕ} {A : Set (Space d)} {h ε q : ℝ}
    (hε : 0 ≤ ε) (hεq : ε ≤ q) (j : ℕ)
    (hgap : 4 * q < ((j : ℝ) + 1) * h)
    (hocc : ∀ i s, (A ∩ isotropicShellCell h ε j i s).Nonempty)
    {x : Space d} (hx : ∀ i, |x i| ≤ q) :
    Thm81.HasStrictSignedConeWitnesses (A ∩ isotropicShell h ε j) x := by
  have hq : 0 ≤ q := le_trans hε hεq
  have hstrict (i : Fin d) (s : Bool) :
      ∃ y ∈ A ∩ isotropicShell h ε j, y - x ∈ strictCone i s := by
    obtain ⟨y, hyA, hycell⟩ := hocc i s
    refine ⟨y, ⟨hyA, ?_⟩, ?_⟩
    · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨s, hycell⟩⟩
    · apply strictCone_of_near_signed_vertices i i s s (r := 0)
        (R := ((j : ℝ) + 1) * h) (ε := q) (by norm_num) hq (by linarith)
      · simpa using hx
      · intro a
        exact (hycell a).trans hεq
  intro i
  obtain ⟨yp, hyp, hpos⟩ := hstrict i true
  obtain ⟨yn, hyn, hneg⟩ := hstrict i false
  exact ⟨⟨yp, hyp, by simpa [strictCone, signedCoord] using hpos⟩,
    ⟨yn, hyn, by simpa [strictCone, signedCoord] using hneg⟩⟩

/-- Well-separated occupied shells yield height growth throughout a fixed
central box, independent of the shell-cell radius. -/
theorem card_le_heightReal_of_isotropic_shells_on_box {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) {h ε q : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (hεq : ε ≤ q)
    (G : Finset ℕ) (hbox : ∀ j ∈ G, 4 * q < ((j : ℝ) + 1) * h)
    (hocc : ∀ j ∈ G, ∀ i s, (A ∩ isotropicShellCell h ε j i s).Nonempty)
    {x : Space d} (hx : ∀ i, |x i| ≤ q) :
    (G.card : ℝ) ≤ heightReal linfNorm A x := by
  apply card_le_heightReal_of_ordered_shells i hA G (isotropicShell h ε)
    {x | ∀ i, |x i| ≤ q} ?_ ?_ x hx
  · intro ℓ j _ hj hlj z hz
    exact isotropicShell_witnesses hh hε hgap hlj (hocc j hj) hz
  · intro j hj z hz
    exact isotropicShell_box_witnesses hε hεq j (hbox j hj) (hocc j hj) hz

/-- Each occupied isotropic shell adds one peeling layer uniformly on the
central coordinate box. -/
theorem card_le_heightReal_of_occupied_isotropic_shells {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (G : Finset ℕ)
    (hocc : ∀ j ∈ G, ∀ i s, (A ∩ isotropicShellCell h ε j i s).Nonempty)
    {x : Space d} (hx : ∀ i, |x i| ≤ ε) :
    (G.card : ℝ) ≤ heightReal linfNorm A x := by
  apply card_le_heightReal_of_ordered_shells i hA G (isotropicShell h ε)
    {x | ∀ i, |x i| ≤ ε} ?_ ?_ x hx
  · intro ℓ j _ hj hlj z hz
    exact isotropicShell_witnesses hh hε hgap hlj (hocc j hj) hz
  · intro j hj z hz
    exact isotropicShell_central_witnesses hh hε hgap j (hocc j hj) hz

end ParetoPeeling.HigherDim
