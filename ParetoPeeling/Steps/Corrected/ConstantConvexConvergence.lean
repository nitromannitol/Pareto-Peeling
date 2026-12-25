import ParetoPeeling.Steps.Corrected.ConstantConvexDirichlet
import ParetoPeeling.Infra.HalfRelaxed

/-! # Pathwise convergence to the support envelope -/

open Filter Set Topology

namespace ParetoPeeling

/-- An upper envelope bound and the lower relaxed-limit supersolution property
imply uniform convergence on the compact closure. -/
theorem tendstoUniformlyOn_constantConvexEnvelope_of_relaxedBounds
    (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hcomp : IsCompatible φ U) {f : Plane → ℝ} (hf : IsAdmissibleDensity U f)
    {c : ℝ} (hc : 0 < c) (hfc : ∀ x ∈ U, f x = c)
    {u : ℕ → Plane → ℝ} {C : ℝ}
    (hnonneg : ∀ n : ℕ, 1 ≤ n → ∀ y : Plane, 0 ≤ u n y)
    (hC : limsup (fun n : ℕ => ⨆ y : Plane, (u n y : EReal)) atTop ≤ (C : EReal))
    (hupper : ∀ x ∈ closure U, upperHalfRelaxedLimit u x ≤ (constantConvexEnvelope φ U c x : EReal))
    (hsuper : IsViscositySupersolutionEReal φ.effHamiltonian f U (lowerHalfRelaxedLimit u)) :
    TendstoUniformlyOn u (constantConvexEnvelope φ U c) atTop (closure U) := by
  have hlow0 : ∀ x, (0 : EReal) ≤ lowerHalfRelaxedLimit u x :=
    le_lowerHalfRelaxedLimit_of_le fun n hn y => EReal.coe_nonneg.2 (hnonneg n hn y)
  have hupC : ∀ x, upperHalfRelaxedLimit u x ≤ C := upperHalfRelaxedLimit_le_of_limsup_le hC
  have hlu := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u
  have h0 : (0 : EReal) ≠ ⊥ := EReal.zero_ne_bot
  obtain ⟨v, hv⟩ : ∃ v : Plane → ℝ, ∀ x, (v x : EReal) = lowerHalfRelaxedLimit u x :=
    ⟨fun x => (lowerHalfRelaxedLimit u x).toReal, fun x => EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top C) ((hlu x).trans (hupC x)))
      (ne_bot_of_le_ne_bot h0 (hlow0 x))⟩
  have hvfun : (fun x => (v x : EReal)) = lowerHalfRelaxedLimit u := funext hv
  have hsuperv : IsViscositySupersolution φ.effHamiltonian f U v :=
    isViscositySupersolutionEReal_coe_iff.1 (by rw [hvfun]; exact hsuper)
  have hvlsc : LowerSemicontinuousOn v (closure U) := lowerSemicontinuousOn_coe_ereal_iff.1
    (by rw [hvfun]; exact (lowerSemicontinuous_lowerHalfRelaxedLimit u).lowerSemicontinuousOn _)
  have hV := constantConvexEnvelope_dirichlet φ hφ hUo hUb hUne hUconv hcomp hc hfc
  have hVv : ∀ x ∈ frontier U, constantConvexEnvelope φ U c x ≤ v x := by
    intro x hx
    rw [hV.2.2 x hx]
    exact EReal.coe_nonneg.1 (by rw [hv]; exact hlow0 x)
  have hcompare := lemma44_comparison φ U f hUo hUb hf.2.1 hf.2.2
    (constantConvexEnvelope φ U c) v hV.1.upperSemicontinuousOn hvlsc hV.2.1.2.1 hsuperv hVv
  have hvV : ∀ x ∈ closure U, v x ≤ constantConvexEnvelope φ U c x := by
    intro x hx
    have h := (hlu x).trans (hupper x hx)
    rw [← hv x] at h
    exact EReal.coe_le_coe_iff.1 h
  have heq : ∀ x ∈ closure U, v x = constantConvexEnvelope φ U c x := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact le_antisymm (hvV x (subset_closure hx)) (hcompare x hx)
    · exact le_antisymm (hvV x (frontier_subset_closure hx)) (hVv x hx)
  have hlow : ∀ x ∈ closure U, lowerHalfRelaxedLimit u x = constantConvexEnvelope φ U c x := by
    intro x hx
    rw [← hv x, heq x hx]
  have hup : ∀ x ∈ closure U, upperHalfRelaxedLimit u x = constantConvexEnvelope φ U c x := by
    intro x hx
    apply le_antisymm (hupper x hx)
    rw [← hlow x hx]
    exact hlu x
  exact tendstoUniformlyOn_of_halfRelaxedLimit_eq hUb.isCompact_closure hup hlow

end ParetoPeeling
