import ParetoPeeling.Steps.Thm81.PrismShellWitness

/-! Reflection of prism shell cells and their strict-cone witnesses. -/

namespace ParetoPeeling.HigherDim

/-- Reflection reverses both signs of a normalized prism shell vertex. -/
theorem neg_mem_prismShellCell {d : ℕ} (i j : Fin d) (h ε : ℝ) (n : ℕ)
    (t : Bool) (a : Fin d) (s : Bool) {x : Space d}
    (hx : x ∈ prismShellCell i j h ε n t a s) :
    -x ∈ prismShellCell i j h ε n (!t) a (!s) := by
  intro k
  have hc : prismShellCenter i j h n (!t) a (!s) k =
      -prismShellCenter i j h n t a s k := by
    cases t <;> cases s <;>
      simp only [prismShellCenter, Bool.not_false, Bool.not_true, boolSgn] <;>
      split_ifs <;> simp_all
  rw [hc]
  simpa only [PiLp.neg_apply, neg_sub_neg, abs_sub_comm] using hx k

/-- Reflection supplies the two negative longitudinal cone witnesses. -/
theorem prismShellCell_negative_longitudinal_witnesses {d : ℕ} (i j : Fin d)
    (hji : j ≠ i) (δ h ε : ℝ) (hδ : 0 < δ) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 4 * ε < h) {n m : ℕ} (hnm : n < m)
    (t : Bool) (a : Fin d) (s : Bool) {x y z : Space d}
    (hx : x ∈ prismShellCell i j h ε n t a s)
    (hy : y ∈ prismShellCell i j h ε m false j false)
    (hz : z ∈ prismShellCell i j h ε m true j false) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone i false ∧
    prismLinear i j δ z - prismLinear i j δ x ∈ strictCone j false := by
  have hx' := neg_mem_prismShellCell i j h ε n t a s hx
  have hy' := neg_mem_prismShellCell i j h ε m false j false hy
  have hz' := neg_mem_prismShellCell i j h ε m true j false hz
  have hw := prismShellCell_longitudinal_witnesses i j hji δ h ε hδ hh hε hgap hnm
    (!t) a (!s) hx' hy' hz'
  exact ⟨prism_reflect_vertex_witness i j i δ x y hw.1,
    prism_reflect_vertex_witness i j j δ x z hw.2⟩

/-- A negative transverse shell vertex supplies a negative cone witness. -/
theorem prismShellCell_negative_transverse_witness {d : ℕ} (i j k : Fin d)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (δ h ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgap : 8 * ε < h) {n m : ℕ} (hnm : n < m)
    (t : Bool) (a : Fin d) (s : Bool) {x y : Space d}
    (hx : x ∈ prismShellCell i j h ε n t a s)
    (hy : y ∈ prismShellCell i j h ε m t k false) :
    prismLinear i j δ y - prismLinear i j δ x ∈ strictCone k false := by
  have hx' := neg_mem_prismShellCell i j h ε n t a s hx
  have hy' := neg_mem_prismShellCell i j h ε m t k false hy
  have hw := prismShellCell_transverse_witness i j k hji hki hkj δ h ε hδ0 hδ1
    hh hε hgap hnm (!t) a (!s) hx' hy'
  exact prism_reflect_vertex_witness i j k δ x y hw

end ParetoPeeling.HigherDim
