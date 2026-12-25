import ParetoPeeling.Steps.Thm81.PrismShellCell
import ParetoPeeling.Steps.Thm81.PrismWitness

/-! Strict longitudinal cone witnesses supplied by prism shell cells. -/

namespace ParetoPeeling.HigherDim

/-- The two positive longitudinal cones see the corresponding outer prism
vertices from every inner prism shell cell. -/
theorem prismShellCell_longitudinal_witnesses {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ h ε : ℝ) (hδ : 0 < δ) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 4 * ε < h) {n m : ℕ} (hnm : n < m)
    (t : Bool) (a : Fin d) (s : Bool) {x y z : Space d}
    (hx : x ∈ prismShellCell i j h ε n t a s)
    (hy : y ∈ prismShellCell i j h ε m true j true)
    (hz : z ∈ prismShellCell i j h ε m false j true) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone i true ∧
    prismLinear i j δ z - prismLinear i j δ x ∈ strictCone j true := by
  let r : ℝ := ((n : ℝ) + 1) * h
  let R : ℝ := ((m : ℝ) + 1) * h
  have hR : r + 4 * ε < R := by
    have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    dsimp [r, R]
    nlinarith
  obtain ⟨_, hxi, hxj, hxother, _⟩ :=
    prismShellCell_vertex_bounds i j hji h ε (le_of_lt hh) hε n t a s hx
  have hyi : |y i - R| ≤ ε := by simpa [prismShellCell, prismShellCenter, R, boolSgn] using hy i
  have hyj : |y j - 2 * R| ≤ ε := by
    have q := hy j
    simpa [prismShellCell, prismShellCenter, R, boolSgn, hji, mul_comm] using q
  have hyo : ∀ k, k ≠ i → k ≠ j → |y k| ≤ ε := by
    intro k hki hkj
    simpa [prismShellCell, prismShellCenter, hki, hkj] using hy k
  have hzi : |z i + R| ≤ ε := by
    have q := hz i
    simpa [prismShellCell, prismShellCenter, R, boolSgn, sub_neg_eq_add] using q
  have hzj : |z j - 2 * R| ≤ ε := by
    have q := hz j
    simpa [prismShellCell, prismShellCenter, R, boolSgn, hji, mul_comm] using q
  have hzo : ∀ k, k ≠ i → k ≠ j → |z k| ≤ ε := by
    intro k hki hkj
    simpa [prismShellCell, prismShellCenter, hki, hkj] using hz k
  exact ⟨prism_first_vertex_witness i j hji δ r R ε hδ hε hR x y hxi hyi hyj hxj hxother hyo,
    prism_second_vertex_witness i j hji δ r R ε hδ hε hR x z hxi hzi hzj hxj hxother hzo⟩

/-- A matching longitudinal sign and a positive transverse vertex supply
the corresponding positive transverse strict-cone witness. -/
theorem prismShellCell_transverse_witness {d : ℕ} (i j k : Fin d)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (δ h ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 8 * ε < h) {n m : ℕ} (hnm : n < m)
    (t : Bool) (a : Fin d) (s : Bool) {x y : Space d}
    (hx : x ∈ prismShellCell i j h ε n t a s)
    (hy : y ∈ prismShellCell i j h ε m t k true) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone k true := by
  let r : ℝ := ((n : ℝ) + 1) * h
  let R : ℝ := ((m : ℝ) + 1) * h
  have hR : r + 8 * ε < R := by
    have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    dsimp [r, R]
    nlinarith
  have hrR : r ≤ R := by nlinarith
  obtain ⟨hxi, _, _, hxpair, hxtriple⟩ :=
    prismShellCell_vertex_bounds i j hji h ε (le_of_lt hh) hε n t a s hx
  have hyi : |y i - boolSgn t * R| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, R, mul_comm] using hy i
  have hyj : |y j| ≤ ε := by
    have hjk : j ≠ k := Ne.symm hkj
    simpa [prismShellCell, prismShellCenter, hji, hjk] using hy j
  have hyk : |y k - R| ≤ ε := by
    simpa [prismShellCell, prismShellCenter, R, hki, hkj, boolSgn] using hy k
  have hyo : ∀ l, l ≠ k → l ≠ i → l ≠ j → |y l| ≤ ε := by
    intro l hlk hli hlj
    simpa [prismShellCell, prismShellCenter, hli, hlk] using hy l
  exact prism_other_vertex_witness i j k hji hki hkj δ r R ε hδ0 hδ1 hrR hR t x y
    hxi hyi hyj hyk (hxpair k hki hkj)
    (fun l hlk hli hlj => hxtriple k l hki hli hkj hlj hlk.symm) hyo

end ParetoPeeling.HigherDim
