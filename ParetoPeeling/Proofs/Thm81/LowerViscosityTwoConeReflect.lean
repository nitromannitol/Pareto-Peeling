import ParetoPeeling.Statements.Thm81Replacement
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed
import ParetoPeeling.Steps.Thm81.ChainShapeEnclosure
import ParetoPeeling.Steps.Thm81.Chains

/-! # Coordinate reflections and the peeling data (two-active-cone case)

`reflectLin j` flips the sign of the coordinate `j`. It is a linear involutive isometry of the
sup-norm and of the Euclidean norm, so it commutes with the Pareto hull, the peeling, the heights,
the relaxed infima and the lower half-relaxed limit, and it maps smooth test functions to smooth
test functions. These facts reduce the case of the same-sign active pair to the thin-prism case. -/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

/-- The coordinate reflection at `j`: the sign of the `j`-th coordinate is flipped. -/
noncomputable def reflectLin {d : ℕ} (j : Fin d) : Space d →ₗ[ℝ] Space d where
  toFun v := WithLp.toLp 2 (fun l => if l = j then -v l else v l)
  map_add' v w := by
    ext l
    by_cases h : l = j <;> simp [h, add_comm]
  map_smul' c v := by
    ext l
    by_cases h : l = j <;> simp [h]

theorem reflectLin_apply {d : ℕ} (j : Fin d) (v : Space d) (l : Fin d) :
    reflectLin j v l = if l = j then -v l else v l := by
  simp [reflectLin]

theorem reflectLin_reflectLin {d : ℕ} (j : Fin d) (v : Space d) :
    reflectLin j (reflectLin j v) = v := by
  ext l
  by_cases h : l = j <;> simp [reflectLin_apply, h]

/-- The reflection as a linear equivalence (it is its own inverse). -/
noncomputable def reflectEquiv {d : ℕ} (j : Fin d) : Space d ≃ₗ[ℝ] Space d :=
  LinearEquiv.ofInvolutive (reflectLin j) (reflectLin_reflectLin j)

theorem linfNorm_reflectLin_le {d : ℕ} (j : Fin d) (v : Space d) :
    linfNorm (reflectLin j v) ≤ linfNorm v := by
  apply linfNorm_le_of_forall_abs_le (by unfold linfNorm; exact norm_nonneg _)
  intro l
  rw [reflectLin_apply]
  split_ifs
  · rw [abs_neg]
    exact abs_coordinate_le_linfNorm v l
  · exact abs_coordinate_le_linfNorm v l

theorem linfNorm_reflectLin {d : ℕ} (j : Fin d) (v : Space d) :
    linfNorm (reflectLin j v) = linfNorm v := by
  apply le_antisymm (linfNorm_reflectLin_le j v)
  have h := linfNorm_reflectLin_le j (reflectLin j v)
  rwa [reflectLin_reflectLin] at h

theorem norm_reflectLin {d : ℕ} (j : Fin d) (v : Space d) : ‖reflectLin j v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [reflectLin_apply]
  split_ifs <;> simp [norm_neg]

theorem dist_reflectLin {d : ℕ} (j : Fin d) (u v : Space d) :
    dist (reflectLin j u) (reflectLin j v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_reflectLin]

theorem mem_paretoHull_reflectLin {d : ℕ} (j : Fin d) (A : Set (Space d)) (x : Space d) :
    x ∈ paretoHull linfNorm (reflectLin j '' A) ↔ reflectLin j x ∈ paretoHull linfNorm A := by
  simp only [paretoHull, Set.mem_setOf_eq]
  constructor
  · intro h y hy
    have hne : reflectLin j y ≠ x := fun e => hy (by rw [← reflectLin_reflectLin j y, e])
    obtain ⟨b, ⟨a, ha, rfl⟩, hlt⟩ := h (reflectLin j y) hne
    refine ⟨a, ha, ?_⟩
    have e1 : reflectLin j a - x = reflectLin j (a - reflectLin j x) := by
      rw [map_sub, reflectLin_reflectLin]
    have e2 : reflectLin j a - reflectLin j y = reflectLin j (a - y) := by
      rw [map_sub]
    rw [e1, e2, linfNorm_reflectLin, linfNorm_reflectLin] at hlt
    exact hlt
  · intro h y hy
    have hne : reflectLin j y ≠ reflectLin j x := fun e => hy (by
      have := congrArg (reflectLin j) e
      simp only [reflectLin_reflectLin] at this
      exact this)
    obtain ⟨a, ha, hlt⟩ := h (reflectLin j y) hne
    refine ⟨reflectLin j a, ⟨a, ha, rfl⟩, ?_⟩
    have e1 : reflectLin j a - x = reflectLin j (a - reflectLin j x) := by
      rw [map_sub, reflectLin_reflectLin]
    have e2 : reflectLin j a - y = reflectLin j (a - reflectLin j y) := by
      rw [map_sub, reflectLin_reflectLin]
    rw [e1, e2, linfNorm_reflectLin, linfNorm_reflectLin]
    exact hlt

theorem paretoHull_reflectLin {d : ℕ} (j : Fin d) (A : Set (Space d)) :
    paretoHull linfNorm (reflectLin j '' A) = reflectLin j '' paretoHull linfNorm A := by
  ext x
  constructor
  · intro hx
    exact ⟨reflectLin j x, (mem_paretoHull_reflectLin j A x).1 hx, reflectLin_reflectLin j x⟩
  · rintro ⟨z, hz, rfl⟩
    exact (mem_paretoHull_reflectLin j A (reflectLin j z)).2 (by
      rw [reflectLin_reflectLin]
      exact hz)

theorem interior_reflectLin_image {d : ℕ} (j : Fin d) (S : Set (Space d)) :
    interior (reflectLin j '' S) = reflectLin j '' interior S :=
  ((reflectEquiv j).toContinuousLinearEquiv.toHomeomorph.image_interior _).symm

theorem peel_reflectLin {d : ℕ} (j : Fin d) (A : Set (Space d)) (k : ℕ) :
    peel linfNorm (reflectLin j '' A) k = reflectLin j '' peel linfNorm A k := by
  induction k with
  | zero =>
      simp only [peel]
      ext x
      exact ⟨fun _ => ⟨reflectLin j x, trivial, reflectLin_reflectLin j x⟩, fun _ => trivial⟩
  | succ k ih =>
      have hinj : Function.Injective (reflectLin j) := by
        intro u v huv
        have := congrArg (reflectLin j) huv
        simp only [reflectLin_reflectLin] at this
        exact this
      rw [peel, peel, ih, interior_reflectLin_image, ← Set.image_inter hinj,
        paretoHull_reflectLin]

theorem height_reflectLin {d : ℕ} (j : Fin d) (A : Set (Space d)) (x : Space d) :
    height linfNorm (reflectLin j '' A) (reflectLin j x) = height linfNorm A x := by
  unfold height
  congr 1
  ext k
  simp only [mem_setOf_eq]
  rw [peel_reflectLin, interior_reflectLin_image]
  constructor
  · rintro ⟨hk, y, hy, hyx⟩
    have h2 := congrArg (reflectLin j) hyx
    simp only [reflectLin_reflectLin] at h2
    refine ⟨hk, ?_⟩
    rw [← h2]
    exact hy
  · rintro ⟨hk, hx⟩
    exact ⟨hk, x, hx, rfl⟩

theorem heightReal_reflectLin {d : ℕ} (j : Fin d) (A : Set (Space d)) (x : Space d) :
    heightReal linfNorm (reflectLin j '' A) (reflectLin j x) = heightReal linfNorm A x := by
  unfold heightReal
  rw [height_reflectLin]

theorem rescaledHeight_reflectLin_image {d : ℕ} (j : Fin d) (n : ℕ) (A : Set (Space d))
    (y : Space d) :
    rescaledHeight linfNorm n (reflectLin j '' A) y =
      rescaledHeight linfNorm n A (reflectLin j y) := by
  have h := heightReal_reflectLin j A (reflectLin j y)
  simp only [reflectLin_reflectLin] at h
  unfold rescaledHeight
  rw [h]

theorem relaxedInf_reflectLin_comp {d : ℕ} (j : Fin d) (u : ℕ → Space d → ℝ) (δ : ℝ)
    (y : Space d) :
    relaxedInf (fun n z => u n (reflectLin j z)) δ y = relaxedInf u δ (reflectLin j y) := by
  unfold relaxedInf
  apply le_antisymm
  · apply le_iInf₂
    intro n hn
    apply le_iInf₂
    intro w hw
    have e : ‖reflectLin j w - y‖ = ‖w - reflectLin j y‖ := by
      rw [← norm_reflectLin j (reflectLin j w - y), map_sub, reflectLin_reflectLin]
    have hw' : ‖reflectLin j w - y‖ + (n : ℝ)⁻¹ ≤ δ := by
      rw [e]
      exact hw
    refine iInf₂_le_of_le n hn (iInf₂_le_of_le (reflectLin j w) hw' ?_)
    simp only [reflectLin_reflectLin, le_refl]
  · apply le_iInf₂
    intro n hn
    apply le_iInf₂
    intro z hz
    have e : ‖reflectLin j z - reflectLin j y‖ = ‖z - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_reflectLin]
    have hz' : ‖reflectLin j z - reflectLin j y‖ + (n : ℝ)⁻¹ ≤ δ := by
      rw [e]
      exact hz
    exact iInf₂_le_of_le n hn (iInf₂_le_of_le (reflectLin j z) hz' le_rfl)

theorem lowerHalfRelaxedLimit_reflectLin_image {d : ℕ} (j : Fin d) (Z : ℕ → Set (Space d))
    (y : Space d) :
    lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (reflectLin j '' Z n)) y =
      lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Z n)) (reflectLin j y) := by
  have hfun : (fun n => rescaledHeight linfNorm n (reflectLin j '' Z n)) =
      fun n z => rescaledHeight linfNorm n (Z n) (reflectLin j z) := by
    funext n z
    exact rescaledHeight_reflectLin_image j n (Z n) z
  rw [hfun]
  unfold lowerHalfRelaxedLimit
  apply iSup_congr
  intro δ
  apply iSup_congr
  intro _
  exact relaxedInf_reflectLin_comp j _ δ y

theorem fderiv_reflectLin_comp {d : ℕ} (j : Fin d) (ψ : Space d → ℝ) (x v : Space d)
    (hψ : DifferentiableAt ℝ ψ (reflectLin j x)) :
    fderiv ℝ (fun w => ψ (reflectLin j w)) x v = fderiv ℝ ψ (reflectLin j x) (reflectLin j v) := by
  have hE : HasFDerivAt (fun w => reflectLin j w)
      (LinearMap.toContinuousLinearMap (reflectLin j)) x :=
    (LinearMap.toContinuousLinearMap (reflectLin j)).hasFDerivAt
  have h := hψ.hasFDerivAt.comp x hE
  have h2 : fderiv ℝ (fun w => ψ (reflectLin j w)) x =
      (fderiv ℝ ψ (reflectLin j x)).comp (LinearMap.toContinuousLinearMap (reflectLin j)) :=
    h.fderiv
  rw [h2]
  simp

theorem isSmoothTestFunctionAt_reflectLin {d : ℕ} (j : Fin d) (ψ : Space d → ℝ) (x : Space d)
    (h : IsSmoothTestFunctionAt ψ (reflectLin j x)) :
    IsSmoothTestFunctionAt (fun w => ψ (reflectLin j w)) x := by
  obtain ⟨V, hV, hcd⟩ := h
  have hcont : Continuous (fun w => reflectLin j w) :=
    (LinearMap.toContinuousLinearMap (reflectLin j)).continuous
  refine ⟨(fun w => reflectLin j w) ⁻¹' V, ?_, ?_⟩
  · exact hcont.continuousAt.preimage_mem_nhds hV
  · exact hcd.comp (LinearMap.toContinuousLinearMap (reflectLin j)).contDiff.contDiffOn
      (fun w hw => hw)

end ParetoPeeling.HigherDim
