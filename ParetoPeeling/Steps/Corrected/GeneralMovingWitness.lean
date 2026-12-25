import ParetoPeeling.Steps.Corrected.GeneralAscentCones

/-! # Moving queries and strict witnesses -/

open Set Filter
open scoped Pointwise Topology InnerProductSpace

namespace ParetoPeeling

/-- Along any approaching family of lower queries, a fourth high witness
cannot eventually enter the open flat cone. This is the topological part of
the finite-witness strict-drop argument. -/
theorem HasFiniteWitnessProperty.no_approaching_fourth_witness
    {ι : Type*} {L : Filter ι} [L.NeBot] {φ : PlanarNorm} {p y z : Plane}
    {b : Plane → ℝ} {path : ι → Plane}
    (hfw : HasFiniteWitnessProperty φ b) (hp : p ∈ φ.cornerSet)
    (hb : DifferentiableAt ℝ b y)
    (hw : ⟪gradient b y, φ.flatW p⟫_ℝ < 0)
    (hv : ⟪gradient b y, φ.flatV p⟫_ℝ < 0)
    (hz : b y ≤ b z) (hpath : Tendsto path L (𝓝 y))
    (hlow : ∀ᶠ t in L, b (path t) < b y)
    (hcone : ∀ᶠ t in L, z ∈ path t +ᵥ interior (φ.flatCone p)) : False := by
  obtain ⟨a, c, d, ha, ha', hc, hc', hd, hd'⟩ :=
    exists_three_high_cone_witnesses hp hb hw hv
  have hevent {S : Set Plane} (hS : IsOpen S) {z : Plane} (hz : z ∈ y +ᵥ S) :
      ∀ᶠ t in L, z ∈ path t +ᵥ S := by
    rw [mem_vadd_set_iff_sub_mem] at hz
    have htend : Tendsto (fun t => z - path t) L (𝓝 (z - y)) := tendsto_const_nhds.sub hpath
    filter_upwards [htend.eventually (hS.mem_nhds hz)] with t ht
    exact mem_vadd_set_iff_sub_mem.mpr ht
  have h := (show ∀ᶠ t in L, False from by
    filter_upwards [hevent isOpen_interior.neg ha, hevent isOpen_interior hc,
      hevent isOpen_interior.neg hd, hlow, hcone] with t ha hc hd hlo hcone
    exact hfw.not_four_cone_gt hp hcone ha hc hd (lt_of_lt_of_le hlo hz)
      (lt_trans hlo ha') (lt_trans hlo hc') (lt_trans hlo hd'))
  exact h.exists.choose_spec

end ParetoPeeling
