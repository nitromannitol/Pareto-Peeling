import ParetoPeeling.Statements.Thm81Replacement
import ParetoPeeling.Steps.Thm81.NormalizedShapeProperties
import ParetoPeeling.Steps.Thm81.ExpectedShapeReflection
import ParetoPeeling.Steps.Thm81.ConeGeneratorBasis

/-! # The one-active-cone reflection (A1): the Hamiltonian bound from the active cone

If the active signed cone `K = linfCone k s` satisfies `g_K(q) ≤ -⟪p, q⟫` on its interior, and
`⟪p, ·⟫ ≤ 0` on `K`, then the opposite cone `-K = linfCone k (!s)` gives `1 ≤ H_d(p)`, by the
reflection symmetry of the normalized shapes. This is the last step of the one-active-cone case of
the lower viscosity lemma. -/

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

/-- Negation maps the interior of `linfCone k (!s)` into the interior of `linfCone k s`. -/
theorem oneCone_neg_mem_interior {d : ℕ} {k : Fin d} {s : Bool} {q : Space d}
    (hq : q ∈ interior (linfCone k (!s))) : -q ∈ interior (linfCone k s) := by
  have hpre : (fun x : Space d => -x) ⁻¹' linfCone k s = linfCone k (!s) := by
    ext x
    have h := neg_mem_linfCone_iff k (!s) x
    simp only [Bool.not_not] at h
    exact h
  have hint : (fun x : Space d => -x) ⁻¹' interior (linfCone k s) =
      interior ((fun x : Space d => -x) ⁻¹' linfCone k s) :=
    (Homeomorph.neg (Space d)).preimage_interior (linfCone k s)
  rw [hpre] at hint
  have hmem : q ∈ (fun x : Space d => -x) ⁻¹' interior (linfCone k s) := by
    rw [hint]
    exact hq
  exact hmem

/-- One-cone case of the Hamiltonian bound: if the active cone `ks` is nonpositive for `p` and the
chain inequality `g_ks q ≤ -⟪p, q⟫` holds on its interior, then `1 ≤ H_d(p)`. -/
theorem oneCone_one_le_chainHamiltonian {d : ℕ} {g : (Fin d × Bool) → Space d → ℝ}
    (hg : HasNormalizedConeShapes g) {p : Space d} (ks : Fin d × Bool)
    (hks : ∀ q ∈ linfCone ks.1 ks.2, ⟪p, q⟫_ℝ ≤ 0)
    (hu : ∀ q ∈ interior (linfCone ks.1 ks.2), g ks q ≤ -⟪p, q⟫_ℝ) :
    1 ≤ chainHamiltonian g p := by
  have hmem : p ∈ dualCone (linfCone ks.1 (!ks.2)) := by
    show ∀ q ∈ linfCone ks.1 (!ks.2), 0 ≤ ⟪p, q⟫_ℝ
    intro q hq
    have h1 : -q ∈ linfCone ks.1 ks.2 :=
      (neg_mem_linfCone_iff ks.1 ks.2 (-q)).mp (by rw [neg_neg]; exact hq)
    have h2 := hks (-q) h1
    rw [inner_neg_right] at h2
    linarith
  have hsInf : (1 : ℝ) ≤ sInf {r | ∃ q ∈ interior (linfCone ks.1 (!ks.2)),
      r = ⟪p, q⟫_ℝ / g (ks.1, !ks.2) q} := by
    obtain ⟨q0, hq0⟩ := linfCone_interior_nonempty ks.1 (!ks.2)
    refine le_csInf ⟨_, q0, hq0, rfl⟩ ?_
    rintro r ⟨q', hq', rfl⟩
    have hpos' : 0 < g (ks.1, !ks.2) q' := (hg (ks.1, !ks.2)).2.2.1 q' hq'
    rw [le_div_iff₀ hpos', one_mul]
    have hint := oneCone_neg_mem_interior hq'
    have hrefl := normalizedConeShape_reflect ks.1 ks.2 g hg (-q') (interior_subset hint)
    rw [neg_neg] at hrefl
    have hu' := hu (-q') hint
    calc g (ks.1, !ks.2) q' = g ks (-q') := hrefl
      _ ≤ -⟪p, -q'⟫_ℝ := hu'
      _ = ⟪p, q'⟫_ℝ := by rw [inner_neg_right, neg_neg]
  have hcone : (1 : ℝ) ≤ coneHamiltonian (linfCone ks.1 (!ks.2)) (g (ks.1, !ks.2)) p := by
    unfold coneHamiltonian
    rw [if_pos hmem]
    exact hsInf
  have hpow : (1 : ℝ) ≤ coneHamiltonian (linfCone ks.1 (!ks.2)) (g (ks.1, !ks.2)) p ^ d :=
    one_le_pow₀ hcone
  unfold chainHamiltonian
  exact le_trans hpow (le_csSup (Set.finite_range _).bddAbove ⟨(ks.1, !ks.2), rfl⟩)

end ParetoPeeling.HigherDim
