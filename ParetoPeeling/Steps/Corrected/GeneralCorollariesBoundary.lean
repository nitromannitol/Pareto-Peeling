import ParetoPeeling.Steps.Corrected.GeneralCorollariesConvergence

/-! # Boundary data under mass-coordinate homeomorphisms -/

open Set Filter MeasureTheory
namespace ParetoPeeling
open Lemma23Counterexample (ellOne)
universe u

/-- Pullback by a homeomorphism preserves continuity on the closure and zero
Dirichlet boundary data. -/
theorem homeomorph_pullback_dirichlet_boundary (T : Plane ≃ₜ Plane)
    (D : Set Plane) (w : Plane → ℝ) (H f : Plane → ℝ)
    (hw : IsViscositySolutionDirichlet H f D w) :
    ContinuousOn (w ∘ T) (closure (T ⁻¹' D)) ∧
      ∀ x ∈ frontier (T ⁻¹' D), (w ∘ T) x = 0 := by
  refine ⟨?_, ?_⟩
  · apply hw.1.comp T.continuous.continuousOn
    intro x hx
    change x ∈ T ⁻¹' closure D
    rw [T.preimage_closure]
    exact hx
  · intro x hx
    apply hw.2.2
    change x ∈ T ⁻¹' frontier D
    rw [T.preimage_frontier]
    exact hx

/-- The product-density candidate has continuous zero Dirichlet boundary
data on the preimage domain. -/
theorem massCoordinates_envelope_boundary (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    (D : Set Plane) (hne : D.Nonempty) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hconv : Convex ℝ D) (c : ℝ) (hc : 0 < c) :
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume)
    ContinuousOn (constantConvexEnvelope ellOne D c ∘ T) (closure (T ⁻¹' D)) ∧
      ∀ x ∈ frontier (T ⁻¹' D), (constantConvexEnvelope ellOne D c ∘ T) x = 0 := by
  let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
  have hfacet : ellOne.HasBoundaryFacet :=
    PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.2
      ⟨Prop43Refutation.cornerUR, Prop43Refutation.cornerUR_mem⟩
  have hpe : IsParetoEfficient ellOne D := lemma41 thm21 ellOne D hD hb hconv
  have hcomp : IsCompatible ellOne D :=
    prop45 thm21 ellOne D Lemma43Printed.isPolyhedral_ellOne hb hD hpe
  have hw := constantConvexEnvelope_dirichlet ellOne hfacet hD hb hne hconv hcomp hc
    (f := fun _ => c) (by simp)
  exact homeomorph_pullback_dirichlet_boundary T D _ _ _ hw

/-- The product-density theorem follows from the interior viscosity
subsolution and supersolution properties of the transported envelope. -/
theorem thm11ProductDensity_of_viscosity (hI : LongestChainBoxInput)
    (hvisc : ∀ (α β : ℝ → ℝ), Continuous α → Continuous β →
      (∀ t, 0 < α t) → (∀ t, 0 < β t) →
      Function.Surjective (fun t => intervalIntegral α 0 t volume) →
      Function.Surjective (fun t => intervalIntegral β 0 t volume) →
      ∀ (D : Set Plane), D.Nonempty → IsOpen D → Bornology.IsBounded D → Convex ℝ D →
      ∀ c : ℝ, 0 < c →
      let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
        (intervalIntegral β 0 (x 1) volume)
      IsViscositySolution ellOne.effHamiltonian
        (fun x => c * α (x 0) * β (x 1)) (T ⁻¹' D)
        (constantConvexEnvelope ellOne D c ∘ T)) : Thm11ProductDensityStmt.{u} := by
  intro φ α β D c hφ hα hβ hαpos hβpos hαsurj hβsurj hne hD hb hconv hc
  have heq : φ = ellOne := by
    have hs : φ.toSeminorm = ellOne.toSeminorm := by
      apply Seminorm.ext
      intro x
      exact (hφ x).trans (Lemma23Counterexample.ellOne_apply x).symm
    cases φ
    cases hs
    rfl
  subst φ
  let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
    (intervalIntegral β 0 (x 1) volume)
  let U := T ⁻¹' D
  let f : Plane → ℝ := fun x => c * α (x 0) * β (x 1)
  let w := constantConvexEnvelope ellOne D c ∘ T
  change IsOpen U ∧ Bornology.IsBounded U ∧ IsParetoEfficient ellOne U ∧
    IsCompatible ellOne U ∧ (∃ m M : ℝ, 0 < m ∧ ∀ x ∈ closure U, m ≤ f x ∧ f x ≤ M) ∧
    IsViscositySolutionDirichlet ellOne.effHamiltonian f U w ∧
    (∀ v : Plane → ℝ, IsViscositySolutionDirichlet ellOne.effHamiltonian f U v →
      EqOn v w (closure U)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight ellOne n (X n ω)) w atTop (closure U)
  obtain ⟨hU, hUb⟩ := massCoordinates_preimage_open_bounded α β hα hβ hαpos hβpos
    hαsurj hβsurj D hD hb
  have hpe : IsParetoEfficient ellOne U := massCoordinates_preimage_efficient α β hα hβ
    hαpos hβpos hαsurj hβsurj D hD hb hconv
  have hcomp : IsCompatible ellOne U := massCoordinates_preimage_compatible α β hα hβ
    hαpos hβpos hαsurj hβsurj D hD hb hconv
  have hf : IsAdmissibleDensity U f := productDensity_admissible α β c hα hβ
    hαpos hβpos hc U hUb
  obtain ⟨hwcont, hwboundary⟩ := massCoordinates_envelope_boundary α β hα hβ hαpos hβpos
    hαsurj hβsurj D hne hD hb hconv c hc
  have hw : IsViscositySolutionDirichlet ellOne.effHamiltonian f U w :=
    ⟨hwcont, hvisc α β hα hβ hαpos hβpos hαsurj hβsurj D hne hD hb hconv c hc, hwboundary⟩
  refine ⟨hU, hUb, hpe, hcomp, productDensity_bounds α β c hα hβ hαpos hβpos hc U hUb,
    hw, ?_, ?_⟩
  · intro v hv
    exact eqOn_closure_of_isViscositySolutionDirichlet lemma44_comparison hU hUb hf hv hw
  · intro Ω _ P _ X hX
    exact ae_tendstoUniformlyOn_productDensity hI α β hα hβ hαpos hβpos hαsurj hβsurj
      D hne hD hb hconv c hc Ω P X hX

end ParetoPeeling
