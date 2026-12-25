import ParetoPeeling.Steps.Sec4.Lemma43
import ParetoPeeling.Proofs.Sec4.LInfEstimate

/-! # Lemma 4.3 (`lemma:boundary-continuity`): proofs of the steps

Proofs of the steps of `ParetoPeeling.Steps.Sec4.Lemma43` (Section 4.4),
and Lemma 4.3 in its corrected form from Propositions 4.1 and 3.1 (`lemma43Corrected_of_prop41_prop31`).

* `lemma43SupportingFlatConeStep_holds`: `Q_p ⊆ Q̃ ∈ 𝒞(U, x₀)` and `U` open give `(x₀ + Q_p) ∩ U = ∅`.
* `lemma43DepthConeChainStep_holds`: a point of `S^{Q_{-p}}_{j+1}(A)` dominates a `Q_{-p}`-chain of `A` of length
  `j + 1` (`exists_isChain_of_mem_qndsHull`), which lies in `x + Q_p` and is a `Q_p`-chain (`Q_{-p} = -Q_p`).
* `lemma43KeyInclusionStep_holds`: eq. `eq:key_inclusion_boundary_estimate` in the coordinates of `L_{Q_p}`, with
  `M = ‖L_{Q_p}‖ + 1` and `R = M (sup_U ‖·‖ + ‖x₀‖)`.
* `lemma43ChainSplitStep_holds`.
* `lemma43ImageIntensityStep_holds`: the change of variables of `exists_map_poissonIntensity_qLinearMap`, with the
  explicit density `g = |det L_{Q_p}^{-1}| 1_{L_{Q_p}(U)} f ∘ L_{Q_p}^{-1} ≤ |det L_{Q_p}^{-1}| sup_U f`.
* `lemma43BoundaryConditionStep_holds`: Step 3.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Pointwise

namespace ParetoPeeling

universe u

/-- `Lemma43SupportingFlatConeStep` holds: if `Q_p ⊆ Q̃` with `Q̃ ∈ 𝒞(U, x₀)`, then `(x₀ + Q_p) ∩ Ū ⊆ ∂U`, which is
disjoint from `U` since `U` is open. -/
theorem lemma43SupportingFlatConeStep_holds : Lemma43SupportingFlatConeStep := by
  intro φ U hU hcomp x₀ hx₀
  obtain ⟨Q, ⟨_, _, hQsub⟩, p, hp, hpQ⟩ := hcomp x₀ hx₀
  refine ⟨p, hp, eq_empty_of_forall_notMem fun y hy => ?_⟩
  have hfr : y ∈ frontier U := hQsub ⟨vadd_set_mono hpQ hy.1, subset_closure hy.2⟩
  rw [hU.frontier_eq] at hfr
  exact hfr.2 hy.2

/-- `Lemma43DepthConeChainStep` holds: `s^{Q_{-p}}_A(x) ≤ ℓ^{Q_p}(A ∩ (x + Q_p))`. -/
theorem lemma43DepthConeChainStep_holds : Lemma43DepthConeChainStep := by
  intro φ p hp A x
  have hp' : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.2 hp
  have hneg : ∀ y, y ∈ φ.flatCone (-p) ↔ -y ∈ φ.flatCone p := fun y => by
    rw [PlanarNorm.flatCone_neg]; rfl
  refine encard_le_of_forall_le fun n hn => ⟨hn.1, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
  obtain ⟨C, hCA, hCc, hCcard, hCx⟩ := exists_isChain_of_mem_qndsHull
    (fun _ hx _ hy => add_mem_flatCone hx hy) (fun t ht => smul_flatW_mem_flatCone hp' ht) j x
    (interior_subset hn.2)
  have hC' : C ⊆ A ∩ (x +ᵥ φ.flatCone p) := fun c hc => by
    refine ⟨hCA hc, c - x, ?_, by simp [vadd_eq_add]⟩
    have := (hneg (x - c)).1 (hCx c hc)
    rwa [neg_sub] at this
  have hCc' : IsChain (ConeLE (φ.flatCone p)) C := fun a ha b hb hab =>
    (hCc ha hb hab).symm.imp
      (fun h => by have := (hneg (a - b)).1 h; rwa [neg_sub] at this)
      (fun h => by have := (hneg (b - a)).1 h; rwa [neg_sub] at this)
  calc ((j + 1 : ℕ) : ℕ∞) = C.encard := by rw [hCcard]; push_cast; rfl
    _ ≤ qLongestChain (φ.flatCone p) (A ∩ (x +ᵥ φ.flatCone p)) :=
      le_iSup_of_le C (le_iSup_of_le hC' (le_iSup_of_le hCc' le_rfl))

/-- `Lemma43KeyInclusionStep` holds: in the coordinates `z = L_{Q_p}(y)`, a point `y ∈ (x + Q_p) ∩ U` with
`x ∈ B(x₀, δ)` has `z ≥ L(x) ≥ L(x₀) - Mδ (1, 1)`, `|z - L(x₀)| ≤ R` and `z ≱ L(x₀)` (as `y ∉ x₀ + Q_p`). -/
theorem lemma43KeyInclusionStep_holds : Lemma43KeyInclusionStep := by
  intro φ p hp
  have hc := cross_flatW_flatV_ne_zero hp
  set e := qLinearEquiv hc with he
  set L := qLinearMap (φ.flatW p) (φ.flatV p) with hLdef
  have hL : ⇑e.symm = L := coe_qLinearEquiv_symm hc
  set T : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap (e.symm : Plane →ₗ[ℝ] Plane) with hTdef
  have hT : ∀ z, T z = L z := fun z => by rw [← hL]; rfl
  have hLsub : ∀ y z, L y - L z = L (y - z) := fun y z => by rw [← hL, map_sub]
  have hLadd : ∀ y z, L (y + z) = L y + L z := fun y z => by rw [← hL, map_add]
  set M := ‖T‖ + 1 with hMdef
  have hM : 0 < M := by positivity
  have hbd : ∀ z (i : Fin 2), |L z i| ≤ M * ‖z‖ := fun z i =>
    calc |L z i| ≤ ‖L z‖ := abs_apply_le_norm _ i
      _ = ‖T z‖ := by rw [hT]
      _ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      _ ≤ M * ‖z‖ := by nlinarith [norm_nonneg z]
  have hbd' : ∀ y z (i : Fin 2), |L y i - L z i| ≤ M * ‖y - z‖ := fun y z i => by
    have := hbd (y - z) i
    rwa [← hLsub, PiLp.sub_apply] at this
  refine ⟨M, hM, fun U x₀ hUb hempty => ?_⟩
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hUb
  refine ⟨M * (|r| + ‖x₀‖), by positivity, fun δ hδ x hx => ?_⟩
  rintro z ⟨y, ⟨⟨q, ⟨a, b, ha, hb, hq⟩, hqy⟩, hyU⟩, rfl⟩
  have hy : y = x + (a • φ.flatW p + b • φ.flatV p) := by rw [← hqy, hq]; simp only [vadd_eq_add]
  have hLy : L y = L x + pt a b := by rw [hy, hLadd, hLdef, qLinearMap_smul_add_smul hc]
  have hy0 : L y 0 = L x 0 + a := by rw [hLy, PiLp.add_apply, pt_zero]
  have hy1 : L y 1 = L x 1 + b := by rw [hLy, PiLp.add_apply, pt_one]
  have hxx : ∀ i, |L x i - L x₀ i| ≤ M * δ := fun i =>
    (hbd' x x₀ i).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hM.le)
  have hyy : ∀ i, |L y i - L x₀ i| ≤ M * (|r| + ‖x₀‖) := fun i =>
    (hbd' y x₀ i).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le y x₀).trans (add_le_add ((hr y hyU).trans (le_abs_self r)) le_rfl)) hM.le)
  have hnot : L y 0 < L x₀ 0 ∨ L y 1 < L x₀ 1 := by
    by_contra hcon
    push Not at hcon
    refine (eq_empty_iff_forall_notMem.1 hempty) y ⟨⟨y - x₀, ⟨L (y - x₀) 0, L (y - x₀) 1, ?_, ?_, ?_⟩,
      by simp [vadd_eq_add]⟩, hyU⟩
    · rw [← hLsub, PiLp.sub_apply]; linarith [hcon.1]
    · rw [← hLsub, PiLp.sub_apply]; linarith [hcon.2]
    · rw [← hL]
      exact ((qLinearEquiv_apply hc (e.symm (y - x₀))).symm.trans (e.apply_symm_apply _)).symm
  obtain ⟨hx0l, -⟩ := abs_le.1 (hxx 0)
  obtain ⟨hx1l, -⟩ := abs_le.1 (hxx 1)
  obtain ⟨-, hy0u⟩ := abs_le.1 (hyy 0)
  obtain ⟨-, hy1u⟩ := abs_le.1 (hyy 1)
  simp only [mem_union, rect, mem_setOf_eq, PiLp.sub_apply, PiLp.add_apply, pt_zero, pt_one, add_zero]
  rcases hnot with h | h
  · left; refine ⟨by linarith, h.le, by linarith, by linarith⟩
  · right; refine ⟨by linarith, by linarith, by linarith, h.le⟩

/-- `Lemma43ChainSplitStep` holds: a chain of `K ∪ K'` with a point outside `K` (so with first coordinate
`> a₀`) has no point of `K \ K'` (second coordinate `> a₁`, first `≤ a₀`), since such two points are incomparable. -/
theorem lemma43ChainSplitStep_holds : Lemma43ChainSplitStep := by
  intro a η R S hR hS
  have memK : ∀ z, z ∈ rect (a - pt η η) (a + pt 0 R) ↔
      a 0 - η ≤ z 0 ∧ z 0 ≤ a 0 ∧ a 1 - η ≤ z 1 ∧ z 1 ≤ a 1 + R := fun z => by
    simp only [rect, mem_setOf_eq, PiLp.sub_apply, PiLp.add_apply, pt_zero, pt_one, add_zero]
  have memK' : ∀ z, z ∈ rect (a - pt η η) (a + pt R 0) ↔
      a 0 - η ≤ z 0 ∧ z 0 ≤ a 0 + R ∧ a 1 - η ≤ z 1 ∧ z 1 ≤ a 1 := fun z => by
    simp only [rect, mem_setOf_eq, PiLp.sub_apply, PiLp.add_apply, pt_zero, pt_one, add_zero]
  unfold longestChain
  refine iSup₂_le fun C hCS => iSup_le fun hC => ?_
  by_cases hK : C ⊆ rect (a - pt η η) (a + pt 0 R)
  · exact le_max_of_le_left (le_iSup₂_of_le C (subset_inter hCS hK) (le_iSup_of_le hC le_rfl))
  refine le_max_of_le_right (le_iSup₂_of_le C (subset_inter hCS ?_) (le_iSup_of_le hC le_rfl))
  obtain ⟨c, hcC, hcK⟩ := not_subset.1 hK
  have hcK' := (memK' c).1 ((hS (hCS hcC)).resolve_left hcK)
  have hc0 : a 0 < c 0 := by
    by_contra h
    push Not at h
    exact hcK ((memK c).2 ⟨hcK'.1, h, hcK'.2.2.1, by linarith [hcK'.2.2.2]⟩)
  intro c' hc'
  by_contra hc'K'
  have hc'K := (hS (hCS hc')).resolve_right hc'K'
  have hc'Km := (memK c').1 hc'K
  have hc'1 : a 1 < c' 1 := by
    by_contra h
    push Not at h
    exact hc'K' ((memK' c').2 ⟨hc'Km.1, by linarith [hc'Km.2.1], hc'Km.2.2.1, h⟩)
  have hne : c ≠ c' := by rintro rfl; exact hcK hc'K
  rcases hC hcC hc' hne with h | h
  · linarith [h.1, hc'Km.2.1]
  · linarith [h.2, hcK'.2.2.2]

/-- `Lemma43ImageIntensityStep` holds, with `J = |det L_{Q_p}^{-1}|` and
`g = J 1_{L_{Q_p}(U)} f ∘ L_{Q_p}^{-1}` (the change of variables of `exists_map_poissonIntensity_qLinearMap`). -/
theorem lemma43ImageIntensityStep_holds : Lemma43ImageIntensityStep := by
  intro φ p hp
  have hc := cross_flatW_flatV_ne_zero hp
  set e := qLinearEquiv hc with he
  set L := qLinearMap (φ.flatW p) (φ.flatV p) with hLdef
  have hL : ⇑e.symm = L := coe_qLinearEquiv_symm hc
  have hdet : LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane) ≠ 0 := e.symm.isUnit_det'.ne_zero
  set c := |(LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane))⁻¹| with hcdef
  refine ⟨c, abs_pos.2 (inv_ne_zero hdet), fun U f hU hf => ?_⟩
  let em : Plane ≃ᵐ Plane := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hem : ⇑em = L := rfl
  have hLm : Measurable L := measurable_qLinearMap hc
  have hvol : Measure.map L volume = ENNReal.ofReal c • (volume : Measure Plane) := by
    rw [← hL]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hLU : L '' U = e ⁻¹' U := by rw [← hL]; exact e.image_symm_eq_preimage U
  have he_cont : Continuous e := e.toContinuousLinearEquiv.continuous
  have hLUm : MeasurableSet (L '' U) := (hLU ▸ hU.preimage he_cont).measurableSet
  have hmemLU : ∀ z, z ∈ L '' U → e z ∈ U := fun z hz => by rw [hLU] at hz; exact hz
  obtain ⟨Cf, hCf⟩ := hf.1
  have hbdd : BddAbove (f '' U) := ⟨Cf, by rintro _ ⟨y, hy, rfl⟩; exact hCf y hy⟩
  have hS0 : 0 ≤ sSup (f '' U) := Real.sSup_nonneg (by rintro _ ⟨y, hy, rfl⟩; exact (hf.2.1 y hy).le)
  set g : Plane → ℝ := fun z => c * (L '' U).indicator (fun z => f (e z)) z with hgdef
  have hind0 : ∀ z, 0 ≤ (L '' U).indicator (fun z => f (e z)) z := fun z =>
    indicator_nonneg (fun z hz => (hf.2.1 _ (hmemLU z hz)).le) z
  have hindS : ∀ z, (L '' U).indicator (fun z => f (e z)) z ≤ sSup (f '' U) := fun z => by
    by_cases hz : z ∈ L '' U
    · rw [indicator_of_mem hz]; exact le_csSup hbdd (mem_image_of_mem f (hmemLU z hz))
    · rw [indicator_of_notMem hz]; exact hS0
  have hindle : ∀ z, (L '' U).indicator (fun z => f (e z)) z ≤ max Cf 0 := fun z => by
    by_cases hz : z ∈ L '' U
    · rw [indicator_of_mem hz]; exact (hCf _ (hmemLU z hz)).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz]; exact le_max_right _ _
  refine ⟨g, fun z => mul_nonneg (abs_nonneg _) (hind0 z),
    fun z => mul_le_mul_of_nonneg_left (hindS z) (abs_nonneg _), fun K _ => ?_, fun n => ?_⟩
  · have hmeas : AEMeasurable ((L '' U).indicator (fun z => f (e z))) (volume.restrict K) :=
      (aemeasurable_indicator_iff hLUm).2
        ((hf.2.2.comp he_cont.continuousOn fun z hz => hmemLU z hz).aemeasurable hLUm)
    refine memLp_top_of_bound ((hmeas.const_mul c).aestronglyMeasurable) (c * max Cf 0) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hind0 z))]
    exact mul_le_mul_of_nonneg_left (hindle z) (abs_nonneg _)
  · ext S hS
    rw [Measure.map_apply hLm hS, poissonIntensity_apply _ _ (hLm hS), poissonIntensity_apply _ _ hS, inter_univ,
      inter_comm, ← setLIntegral_indicator hU.measurableSet]
    set F : Plane → ℝ≥0∞ := (L '' U).indicator (fun z => ENNReal.ofReal ((n : ℝ) * f (e z))) with hF
    have hcomp : ∀ x, U.indicator (fun x => ENNReal.ofReal ((n : ℝ) * f x)) x = F (L x) := fun x => by
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, hF, indicator_of_mem (mem_image_of_mem L hx), ← hL, e.apply_symm_apply]
      · rw [indicator_of_notMem hx, hF,
          indicator_of_notMem fun h => hx ((injective_qLinearMap hc).mem_set_image.1 h)]
    have hRHS : ∀ z, ENNReal.ofReal ((n : ℝ) * g z) = ENNReal.ofReal c * F z := fun z => by
      by_cases hz : z ∈ L '' U
      · simp only [hgdef, hF, indicator_of_mem hz]
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1
        ring
      · simp [hgdef, hF, indicator_of_notMem hz]
    simp_rw [hcomp, hRHS]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ∫⁻ z in S, F z ∂(Measure.map L volume) = ∫⁻ x in L ⁻¹' S, F (L x) := by
      rw [← hem, MeasurableEquiv.restrict_map, lintegral_map_equiv]
    rw [← h1, hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- `Lemma43BoundaryConditionStep` holds (Step 3): `0 ≤ u_*(x₀) ≤ u^*(x₀) ≤ ε` for all `ε > 0`. -/
theorem lemma43BoundaryConditionStep_holds : Lemma43BoundaryConditionStep := by
  intro u x₀ hu0 hev
  have hle := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x₀
  have hlow : 0 ≤ lowerHalfRelaxedLimit u x₀ := by
    unfold lowerHalfRelaxedLimit
    exact le_iSup₂_of_le (1 : ℝ) one_pos (le_iInf fun n => le_iInf fun _ => le_iInf fun y => le_iInf fun _ =>
      EReal.coe_nonneg.2 (hu0 n y))
  have hε : ∀ ε : ℝ, 0 < ε → upperHalfRelaxedLimit u x₀ ≤ (ε : EReal) := by
    intro ε hε
    obtain ⟨δ, hδ, hn⟩ := hev ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hn
    have hδ' : 0 < min δ ((N : ℝ) + 1)⁻¹ := lt_min hδ (by positivity)
    unfold upperHalfRelaxedLimit
    refine iInf₂_le_of_le (min δ ((N : ℝ) + 1)⁻¹) hδ'
      (iSup_le fun n => iSup_le fun hn1 => iSup_le fun y => iSup_le fun hy => ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hinv : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
      linarith [norm_nonneg (y - x₀), min_le_right δ ((N : ℝ) + 1)⁻¹]
    have hNn : N ≤ n := by
      have h1 : (N : ℝ) + 1 ≤ n := (inv_le_inv₀ hn0 (by positivity)).1 hinv
      have h2 : N + 1 ≤ n := by exact_mod_cast h1
      omega
    have hyb : y ∈ Metric.closedBall x₀ δ := by
      rw [mem_closedBall_iff_norm]
      linarith [min_le_left δ ((N : ℝ) + 1)⁻¹, inv_nonneg.2 hn0.le]
    exact EReal.coe_le_coe_iff.2 (hN n hNn y hyb)
  have hup : upperHalfRelaxedLimit u x₀ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ε, hε0, hεu⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    exact absurd (hε ε (by exact_mod_cast hε0)) (not_le.2 hεu)
  exact ⟨le_antisymm hup (hlow.trans hle), le_antisymm (hle.trans hup) hlow⟩

/-- **Lemma 4.3, corrected** (`lemma:boundary-continuity`, with the
quantifier order that its proof yields), from Proposition 4.1 and Proposition 3.1 only. -/
theorem lemma43Corrected_of_prop41_prop31 (h41 : Prop41CompareToNDSStmt) (h31 : Prop31LongestChainStmt.{u}) :
    Lemma43BoundaryContinuityCorrectedStmt.{u} :=
  lemma43Corrected_of_steps h41 h31 lemma43SupportingFlatConeStep_holds lemma43DepthConeChainStep_holds
    lemma42ChainChangeOfVariablesStep_holds lemma43KeyInclusionStep_holds lemma43ChainSplitStep_holds
    lemma42LinearBijectionStep_holds lemma43ImageIntensityStep_holds lemma43BoundaryConditionStep_holds

end ParetoPeeling
