import ParetoPeeling.Statements.Thm11BLocal
import ParetoPeeling.Steps.Corrected.BLocalTransfer

/-! # Theorem B with local factors: proof

Localisation of `thm11ProductDensity` (`Steps/Corrected/GeneralCorollariesViscosity.lean`): the
factors are extended by `1` outside their intervals, which gives a global coordinatewise
homeomorphism `T'` of the plane (`BLocalPrimitive`); `T'` agrees with the printed primitives on the
closed box, and is differentiable with differentiable inverse at every point of the open box
(`BLocalViscosity`). The pushforward of the clouds (`BLocalMeasure`), the constant-density
convex-envelope theorem and the exact height transport are the global ones. -/

open MeasureTheory Filter Set

namespace ParetoPeeling

open Lemma23Counterexample (ellOne)

universe u

/-- **Theorem B with local factors** (successor of `thm11ProductDensity`). -/
theorem thm11ProductDensityLocal (hI : LongestChainBoxInput) :
    Thm11ProductDensityLocalStmt.{u} := by
  intro φ α β a₁ a₂ b₁ b₂ s t U c hφ hs ht hαc hβc hαp hβp hαb hβb hne hU hbox hc
  have heq : φ = ellOne := by
    have hs' : φ.toSeminorm = ellOne.toSeminorm := by
      apply Seminorm.ext
      intro x
      exact (hφ x).trans (Lemma23Counterexample.ellOne_apply x).symm
    cases φ
    cases hs'
    rfl
  subst heq
  intro T hconv D f w
  have hα : LocalFactor α a₁ a₂ s := ⟨hs, hαc, hαp, hαb⟩
  have hβ : LocalFactor β b₁ b₂ t := ⟨ht, hβc, hβp, hβb⟩
  have hclo := closure_subset_closedBox hbox
  have hTeq : ∀ x : Plane, x 0 ∈ Icc a₁ a₂ → x 1 ∈ Icc b₁ b₂ →
      T x = coordinateHomeomorph hα.homeo hβ.homeo x := by
    intro x h0 h1
    change pt (intervalIntegral α s (x 0) volume) (intervalIntegral β t (x 1) volume) =
      pt (localPrim α a₁ a₂ s (x 0)) (localPrim β b₁ b₂ t (x 1))
    rw [hα.intervalIntegral_eq_localPrim h0, hβ.intervalIntegral_eq_localPrim h1]
  have hDeq : D = (coordinateHomeomorph hα.homeo hβ.homeo) '' U :=
    Set.image_congr fun x hx => hTeq x (Ioo_subset_Icc_self (hbox x hx).1)
      (Ioo_subset_Icc_self (hbox x hx).2)
  have hUD : (coordinateHomeomorph hα.homeo hβ.homeo) ⁻¹' D = U := by
    rw [hDeq]; exact (coordinateHomeomorph hα.homeo hβ.homeo).injective.preimage_image U
  have hUb : Bornology.IsBounded U := isBounded_of_box hbox
  have hDo : IsOpen D := by
    rw [hDeq]; exact (coordinateHomeomorph hα.homeo hβ.homeo).isOpenMap U hU
  have hDb : Bornology.IsBounded D := by
    rw [hDeq]
    exact ((hUb.isCompact_closure.image
      (coordinateHomeomorph hα.homeo hβ.homeo).continuous).isBounded).subset
      (image_mono subset_closure)
  have hDne : D.Nonempty := hne.image _
  have hfacet : ellOne.HasBoundaryFacet :=
    PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.2
      ⟨Prop43Refutation.cornerUR, Prop43Refutation.cornerUR_mem⟩
  have hDpe : IsParetoEfficient ellOne D := lemma41 thm21 ellOne D hDo hDb hconv
  have hDcomp : IsCompatible ellOne D :=
    prop45 thm21 ellOne D Lemma43Printed.isPolyhedral_ellOne hDb hDo hDpe
  have hpe : IsParetoEfficient ellOne U := by
    have h := coordinateHomeomorph_preimage_efficient hα.homeo hβ.homeo
      hα.localPrim_strictMono hβ.localPrim_strictMono D hDo hDb hconv
    rwa [hUD] at h
  have hcomp : IsCompatible ellOne U :=
    prop45 thm21 ellOne U Lemma43Printed.isPolyhedral_ellOne hUb hU hpe
  have hf : IsAdmissibleDensity U f := by
    obtain ⟨Ma, hMa⟩ := hαb
    obtain ⟨Mb, hMb⟩ := hβb
    refine ⟨⟨c * Ma * Mb, fun x hx => ?_⟩, fun x hx => ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := hbox x hx
      have h := mul_le_mul (hMa _ h0) (hMb _ h1) (hβp _ h1).le
        ((hαp _ h0).le.trans (hMa _ h0))
      change c * α (x 0) * β (x 1) ≤ c * Ma * Mb
      calc c * α (x 0) * β (x 1) = c * (α (x 0) * β (x 1)) := by ring
        _ ≤ c * (Ma * Mb) := mul_le_mul_of_nonneg_left h hc.le
        _ = c * Ma * Mb := by ring
    · obtain ⟨h0, h1⟩ := hbox x hx
      exact mul_pos (mul_pos hc (hαp _ h0)) (hβp _ h1)
    · have h0 : Continuous fun x : Plane => x 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
      have h1 : Continuous fun x : Plane => x 1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
      have ha : ContinuousOn (fun x : Plane => α (x 0)) U :=
        hαc.comp h0.continuousOn (fun x hx => (hbox x hx).1)
      have hb : ContinuousOn (fun x : Plane => β (x 1)) U :=
        hβc.comp h1.continuousOn (fun x hx => (hbox x hx).2)
      exact (continuousOn_const.mul ha).mul hb
  have hw0 := constantConvexEnvelope_dirichlet ellOne hfacet hDo hDb hDne hconv hDcomp hc
    (f := fun _ => c) (by simp)
  obtain ⟨hwcont, hwbdry⟩ := homeomorph_pullback_dirichlet_boundary
    (coordinateHomeomorph hα.homeo hβ.homeo) D _ _ _ hw0
  rw [hUD] at hwcont hwbdry
  have hbox' : ∀ x ∈ (coordinateHomeomorph hα.homeo hβ.homeo) ⁻¹' D,
      x 0 ∈ Ioo a₁ a₂ ∧ x 1 ∈ Ioo b₁ b₂ := by
    rw [hUD]; exact hbox
  have hvisc : IsViscositySolution ellOne.effHamiltonian f U
      (constantConvexEnvelope ellOne D c ∘ coordinateHomeomorph hα.homeo hβ.homeo) := by
    have h : IsViscositySolution ellOne.effHamiltonian (fun x => c * α (x 0) * β (x 1))
        ((coordinateHomeomorph hα.homeo hβ.homeo) ⁻¹' D)
        (constantConvexEnvelope ellOne D c ∘ coordinateHomeomorph hα.homeo hβ.homeo) :=
      localMassCoordinates_viscositySolution hα hβ D c
        (constantConvexEnvelope ellOne D c) hbox' hw0.2.1 hDo
    rw [hUD] at h
    exact h
  have hD' : IsViscositySolutionDirichlet ellOne.effHamiltonian f U
      (constantConvexEnvelope ellOne D c ∘ coordinateHomeomorph hα.homeo hβ.homeo) :=
    ⟨hwcont, hvisc, hwbdry⟩
  have hweq : ∀ x ∈ closure U,
      w x = (constantConvexEnvelope ellOne D c ∘ coordinateHomeomorph hα.homeo hβ.homeo) x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hclo x hx
    simp only [w, Function.comp, constantConvexEnvelope, constantConvexSupport]
    rw [hTeq x h0 h1]
  have hw : IsViscositySolutionDirichlet ellOne.effHamiltonian f U w :=
    IsViscositySolutionDirichlet.congr_on hU (fun _ _ => rfl)
      (fun x hx => (hweq x hx).symm) hD'
  refine ⟨hUb, hpe, hcomp, hf, hw, ?_, ?_⟩
  · intro v hv
    exact eqOn_closure_of_isViscositySolutionDirichlet lemma44_comparison hU hUb hf hv hw
  · intro Ω _ P _ X hX
    have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
      ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
        fun ω hω => by rwa [inter_univ] at hω
    have hX' : ∀ n : ℕ, IsPoissonPointProcess P (X n)
        (poissonIntensity ((coordinateHomeomorph hα.homeo hβ.homeo) ⁻¹' D)
          fun x => ((n : ℝ) * c) * (localExt α a₁ a₂ (x 0) * localExt β b₁ b₂ (x 1))) := by
      intro n
      rw [hUD]
      have hcongr : ∀ x ∈ U, ((n : ℝ) * c) * (localExt α a₁ a₂ (x 0) * localExt β b₁ b₂ (x 1)) =
          (n : ℝ) * f x := by
        intro x hx
        rw [localExt_of_mem (hbox x hx).1, localExt_of_mem (hbox x hx).2]
        change _ = (n : ℝ) * (c * α (x 0) * β (x 1))
        ring
      rw [poissonIntensity_congr hU.measurableSet hcongr]
      exact hX n
    have hY : ∀ n : ℕ, IsPoissonPointProcess P
        (fun ω => (coordinateHomeomorph hα.homeo hβ.homeo) '' X n ω)
        (poissonIntensity D fun _ => (n : ℝ) * c) := fun n =>
      IsPoissonPointProcess.localMassCoordinates_image hα hβ D hDo.measurableSet ((n : ℝ) * c)
        (mul_nonneg (Nat.cast_nonneg n) hc.le) (hX' n)
    have hconst : IsAdmissibleDensity D (fun _ => c) :=
      ⟨⟨c, by simp⟩, (by simp [hc]), continuous_const.continuousOn⟩
    have hlimit := ae_tendstoUniformlyOn_constantConvexEnvelope hI ellOne D (fun _ => c)
      hfacet hDo hDb hDcomp hconst hDne hconv c hc (by simp) Ω P
      (fun n ω => (coordinateHomeomorph hα.homeo hβ.homeo) '' X n ω) hY
    have hmain := ae_coordinateHomeomorph_tendstoUniformlyOn_heights hα.homeo hβ.homeo
      hα.localPrim_strictMono hβ.localPrim_strictMono D P X (constantConvexEnvelope ellOne D c)
      hfin hlimit
    rw [hUD] at hmain
    filter_upwards [hmain] with ω hω
    exact hω.congr_right (fun x hx => (hweq x hx).symm)

end ParetoPeeling
