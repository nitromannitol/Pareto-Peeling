import ParetoPeeling.Steps.Corrected.CorollaryJ

/-! # Theorem J via Theorem Q

The reparametrized homogeneous support envelope `w = G ∘ V` solves the
Dirichlet problem with density `f = F ∘ V` and has convex positive superlevel
sets, so Theorem Q (`thm11QuasiconcaveIdentified`, through
`inverseRootConvex_conclusion_of_solution`) gives uniqueness on `Ū` and the
almost sure uniform peeling limit for every coupling.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- The density `F ∘ V` is admissible on `U`. -/
theorem isAdmissibleDensity_level (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet) {U : Set Plane}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUconv : Convex ℝ U) {F : ℝ → ℝ} {T : ℝ}
    (hVT : ∀ x ∈ closure U, constantConvexEnvelope φ U 1 x ≤ T)
    (hFc : ContinuousOn F (Ioc 0 T)) (hFpos : ∀ s ∈ Ioc 0 T, 0 < F s)
    (hFM : ∃ M : ℝ, ∀ s ∈ Ioc 0 T, F s ≤ M) :
    IsAdmissibleDensity U (fun x => F (constantConvexEnvelope φ U 1 x)) := by
  have hmem := fun x (hx : x ∈ U) => constantConvexEnvelope_mem_Ioc φ hφ hUo hUb hVT hx
  obtain ⟨M, hM⟩ := hFM
  exact ⟨⟨M, fun x hx => hM _ (hmem x hx)⟩, fun x hx => hFpos _ (hmem x hx),
    hFc.comp (constantConvexEnvelope_continuousOn φ hφ hUo hUb hUconv 1) hmem⟩

/-- **Theorem J.** For a density depending continuously and positively on the
homogeneous support envelope, the reparametrized envelope `∫₀^{V} √F` is the
unique Dirichlet solution and the almost sure uniform peeling limit. -/
theorem thm11LevelDensity (hI : LongestChainBoxInput) : Thm11LevelDensityStmt.{u} := by
  intro φ U V T F hφ hUne hUo hUb hUconv hcomp hV hT hFc hFpos hFM
  obtain rfl : V = constantConvexEnvelope φ U 1 := by
    funext x
    rw [hV x]
    unfold constantConvexEnvelope constantConvexSupport
    rw [Real.sqrt_one, one_mul]
  have hVc := constantConvexEnvelope_continuousOn_closure φ hφ hUo hUconv hUne hUb hcomp one_pos
  have hVT : ∀ x ∈ closure U, constantConvexEnvelope φ U 1 x ≤ T := by
    intro x hx
    rw [hT]
    exact le_csSup (hUb.isCompact_closure.bddAbove_image hVc) (mem_image_of_mem _ hx)
  obtain ⟨M, hM⟩ := hFM
  intro f w
  have hdir : IsViscositySolutionDirichlet φ.effHamiltonian f U w :=
    levelEnvelope_dirichlet φ hφ hUo hUb hUne hUconv hcomp hVT hFc hFpos hM
  have hf : IsAdmissibleDensity U f :=
    isAdmissibleDensity_level φ hφ hUo hUb hUconv hVT hFc hFpos ⟨M, hM⟩
  have hlev : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x} := fun t _ =>
    levelEnvelope_superlevel_convex φ hφ hUo hUb hUne hUconv hVT hFc hM t
  obtain ⟨huniq, hlim⟩ :=
    inverseRootConvex_conclusion_of_solution hI φ U f w hφ hUo hUb hUconv hcomp hf hdir hlev
  exact ⟨hdir, huniq, hlim⟩

end ParetoPeeling
