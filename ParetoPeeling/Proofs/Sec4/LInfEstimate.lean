import ParetoPeeling.Steps.Sec4.Lemma42

/-! # Lemma 4.2 (`lemma:l-inf-estimate`): proofs of the steps

Proofs of the steps of `ParetoPeeling.Steps.Sec4.Lemma42`, and
Lemma 4.2 from Propositions 4.1 and 3.1 (`lemma42_of_prop41_prop31`).

* `exists_isChain_of_mem_qndsHull`, `qndsDepth_le_qLongestChain`: a point of `S^Q_{j+1}(A)` dominates a `Q`-chain
  of `A` of length `j + 1`, so `s^Q_A ≤ ℓ^Q(A)` (eq. `eq:q-longest-chain`), for a cone `Q` closed under
  addition with a direction `d` such that `t d ∈ Q`, `-t d ∉ Q` for `t > 0`.
* `qLinearEquiv`: `z ↦ z₁ w + z₂ v`, the inverse of `L_Q` (eq. `eq:q-linear-map`) as a linear equivalence.
* `qLongestChain_eq_longestChain_image`: `ℓ^Q(A) = ℓ(L_Q(A))`.
* `map_poissonIntensity_qLinearMap`: the change of variables `L_*(g(x) 1_U dx) = |det L^{-1}| 1_{L(U)} g(L^{-1} z) dz`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace ParetoPeeling

universe u

/-! ## Depth and longest chains -/

section Depth

variable {Q A : Set Plane}

/-- A point of the `(j+1)`-st `Q`-nondominated sorting hull `S^Q_{j+1}(A)` `Q`-dominates every
element of some `Q`-chain of `A` of length `j + 1`. Here `Q` is closed under addition and has a direction `d` with
`t d ∈ Q` and `-t d ∉ Q` for all `t > 0` (true for a proper cone). -/
theorem exists_isChain_of_mem_qndsHull (hadd : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q) {d : Plane}
    (hd : ∀ t : ℝ, 0 < t → t • d ∈ Q ∧ -(t • d) ∉ Q) (j : ℕ) :
    ∀ y ∈ qndsHull Q A (j + 1), ∃ C ⊆ A, IsChain (ConeLE Q) C ∧ C.encard = j + 1 ∧ ∀ c ∈ C, ConeLE Q c y := by
  induction j with
  | zero =>
    intro y hy
    rw [zero_add, qndsHull_one] at hy
    simp only [coneDominated, mem_iUnion, mem_setOf_eq] at hy
    obtain ⟨a, ha, hay⟩ := hy
    exact ⟨{a}, singleton_subset_iff.2 ha, IsChain.singleton, by simp, by simpa using hay⟩
  | succ j ih =>
    intro y hy
    have hdef : qndsHull Q A (j + 1 + 1) = coneDominated Q (A ∩ interior (qndsHull Q A (j + 1))) := rfl
    rw [hdef] at hy
    simp only [coneDominated, mem_iUnion, mem_setOf_eq] at hy
    obtain ⟨a, ⟨haA, haint⟩, hay⟩ := hy
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), a - t • d ∈ qndsHull Q A (j + 1) := by
      have hcont : Tendsto (fun t : ℝ => a - t • d) (𝓝 0) (𝓝 (a - (0 : ℝ) • d)) :=
        tendsto_const_nhds.sub (tendsto_id.smul_const d)
      rw [zero_smul, sub_zero] at hcont
      exact (hcont.mono_left nhdsWithin_le_nhds) (mem_interior_iff_mem_nhds.1 haint)
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨C, hCA, hCc, hCcard, hCle⟩ := ih _ ht
    have hlea : ∀ c ∈ C, ConeLE Q c a := fun c hc => by
      have := hadd _ (hd t ht0).1 _ (hCle c hc)
      unfold ConeLE at this ⊢
      convert this using 1
      abel
    have haC : a ∉ C := fun haC => (hd t ht0).2 (by
      have := hCle a haC
      unfold ConeLE at this
      convert this using 1
      abel)
    refine ⟨insert a C, insert_subset haA hCA, hCc.insert fun b hb _ => Or.inr (hlea b hb), ?_, ?_⟩
    · rw [encard_insert_of_notMem haC, hCcard]
      push_cast
      ring
    · rintro c (rfl | hc)
      · exact hay
      · have := hadd _ (hlea c hc) _ hay
        unfold ConeLE at this ⊢
        convert this using 1
        abel

/-- A set of positive integers all at most `ℓ` has at most `ℓ` elements. -/
lemma encard_le_of_forall_le {S : Set ℕ} {ℓ : ℕ∞} (h : ∀ n ∈ S, 1 ≤ n ∧ (n : ℕ∞) ≤ ℓ) : S.encard ≤ ℓ := by
  induction ℓ using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    have hsub : S ⊆ ↑(Finset.Icc 1 m) := fun n hn => by
      obtain ⟨h1, h2⟩ := h n hn
      simpa using ⟨h1, by exact_mod_cast h2⟩
    calc S.encard ≤ (↑(Finset.Icc 1 m) : Set ℕ).encard := encard_le_encard hsub
      _ = m := by rw [encard_coe_eq_coe_finsetCard, Nat.card_Icc]; simp

/-- **The inequality of eq. `eq:q-longest-chain`** (`s^Q_A(x) = ℓ^Q((x - Q) ∩ A)`): the
`Q`-nondominated sorting depth is at most the length of a longest `Q`-chain, `s^Q_A(x) ≤ ℓ^Q(A)`, for every
`A ⊆ ℝ²`, under the hypotheses of `exists_isChain_of_mem_qndsHull`. -/
theorem qndsDepth_le_qLongestChain (hadd : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q) {d : Plane}
    (hd : ∀ t : ℝ, 0 < t → t • d ∈ Q ∧ -(t • d) ∉ Q) (x : Plane) : qndsDepth Q A x ≤ qLongestChain Q A := by
  refine encard_le_of_forall_le fun n hn => ⟨hn.1, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
  obtain ⟨C, hCA, hCc, hCcard, -⟩ := exists_isChain_of_mem_qndsHull hadd hd j x (interior_subset hn.2)
  calc ((j + 1 : ℕ) : ℕ∞) = C.encard := by rw [hCcard]; push_cast; rfl
    _ ≤ qLongestChain Q A := le_iSup_of_le C (le_iSup_of_le hCA (le_iSup_of_le hCc le_rfl))

end Depth

/-! ## The linear bijection `L_Q` -/

section LinearMap

variable {w v : Plane}

/-- `z = (z₁, z₂)`. -/
lemma pt_apply_zero_apply_one (z : Plane) : pt (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> simp

/-- The inverse `z ↦ z₁ w + z₂ v` of `L_Q` (eq. `eq:q-linear-map`), as a linear equivalence of
`ℝ²`, for a basis `{w, v}` (`w × v ≠ 0`); its inverse is `qLinearMap w v` (`qLinearEquiv_symm_apply`). -/
noncomputable def qLinearEquiv (hc : cross w v ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun z := z 0 • w + z 1 • v
  map_add' z z' := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r z := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  invFun := qLinearMap w v
  left_inv z := by
    simp only
    rw [qLinearMap_smul_add_smul hc, pt_apply_zero_apply_one]
  right_inv x := by
    simp only
    rw [qLinearMap_apply hc, pt_zero, pt_one]
    exact (eq_cross_div_smul_add hc x).symm

lemma qLinearEquiv_apply (hc : cross w v ≠ 0) (z : Plane) : qLinearEquiv hc z = z 0 • w + z 1 • v := rfl

lemma coe_qLinearEquiv_symm (hc : cross w v ≠ 0) : ⇑(qLinearEquiv hc).symm = qLinearMap w v := rfl

lemma continuous_qLinearMap (hc : cross w v ≠ 0) : Continuous (qLinearMap w v) := by
  rw [← coe_qLinearEquiv_symm hc]
  exact (qLinearEquiv hc).symm.toContinuousLinearEquiv.continuous

lemma measurable_qLinearMap (hc : cross w v ≠ 0) : Measurable (qLinearMap w v) :=
  (continuous_qLinearMap hc).measurable

lemma injective_qLinearMap (hc : cross w v ≠ 0) : Function.Injective (qLinearMap w v) := by
  rw [← coe_qLinearEquiv_symm hc]
  exact (qLinearEquiv hc).symm.injective

/-- **`ℓ^Q(A) = ℓ(L_Q(A))`** (`L_Q` is an order isomorphism from `≤_Q` to the component-wise order;
the first equality of Lemma 3.1). -/
theorem qLongestChain_eq_longestChain_image {Q : Set Plane} (hQ : IsExtremalPair Q w v) (hc : cross w v ≠ 0)
    (A : Set Plane) : qLongestChain Q A = longestChain (qLinearMap w v '' A) := by
  have hiff := compLE_qLinearMap_iff hQ hc
  have hinj := injective_qLinearMap hc
  refine le_antisymm (iSup_le fun C => iSup_le fun hCA => iSup_le fun hCc => ?_)
    (iSup_le fun C' => iSup_le fun hC'A => iSup_le fun hC'c => ?_)
  · refine le_iSup_of_le (qLinearMap w v '' C) (le_iSup_of_le (image_mono hCA) (le_iSup_of_le
      (hCc.image_of_map_rel _ _ _ fun x y h => (hiff x y).2 h) ?_))
    rw [hinj.encard_image]
  · have himage : qLinearMap w v '' (A ∩ qLinearMap w v ⁻¹' C') = C' := by
      rw [image_inter_preimage, inter_eq_right.2 hC'A]
    refine le_iSup_of_le (A ∩ qLinearMap w v ⁻¹' C') (le_iSup_of_le inter_subset_left (le_iSup_of_le
      (fun x hx y hy hxy => (hC'c hx.2 hy.2 (hinj.ne hxy)).imp (hiff x y).1 (hiff y x).1) ?_))
    rw [← hinj.encard_image (A ∩ qLinearMap w v ⁻¹' C'), himage]

end LinearMap

/-! ## The flat cone `Q_p` -/

section FlatCone

variable {φ : PlanarNorm} {p : Plane}

lemma cross_flatW_flatV_ne_zero (hp : p ∈ φ.cornerSet) : cross (φ.flatW p) (φ.flatV p) ≠ 0 :=
  (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.2.1.ne'

lemma isExtremalPair_flatCone (hp : p ∈ φ.cornerSet) :
    IsExtremalPair (φ.flatCone p) (φ.flatW p) (φ.flatV p) :=
  ⟨(PlanarNorm.isFlatConeBasis_flatW_flatV hp).1, (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.1, rfl⟩

lemma add_mem_flatCone {x y : Plane} (hx : x ∈ φ.flatCone p) (hy : y ∈ φ.flatCone p) :
    x + y ∈ φ.flatCone p := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', rfl⟩ := hy
  exact ⟨a + a', b + b', add_nonneg ha ha', add_nonneg hb hb', by simp only [add_smul]; abel⟩

lemma smul_flatW_mem_flatCone (hp : p ∈ φ.cornerSet) {t : ℝ} (ht : 0 < t) :
    t • φ.flatW p ∈ φ.flatCone p ∧ -(t • φ.flatW p) ∉ φ.flatCone p := by
  refine ⟨⟨t, 0, ht.le, le_rfl, by simp⟩, ?_⟩
  rintro ⟨a, b, ha, hb, hab⟩
  have h : (a + t) • φ.flatW p + b • φ.flatV p = (0 : ℝ) • φ.flatW p + (0 : ℝ) • φ.flatV p := by
    rw [zero_smul, zero_smul, add_zero, add_smul, add_assoc, add_comm (t • _), ← add_assoc, ← hab]
    abel
  have := (eq_of_smul_add_smul_eq (cross_flatW_flatV_ne_zero hp) h).1
  linarith

end FlatCone

/-! ## The steps -/

/-- `Lemma42DepthLongestChainStep` holds. -/
theorem lemma42DepthLongestChainStep_holds : Lemma42DepthLongestChainStep := fun _ _ hp _ x =>
  qndsDepth_le_qLongestChain (fun _ hx _ hy => add_mem_flatCone hx hy)
    (fun _ ht => smul_flatW_mem_flatCone hp ht) x

/-- `Lemma42ChainChangeOfVariablesStep` holds. -/
theorem lemma42ChainChangeOfVariablesStep_holds : Lemma42ChainChangeOfVariablesStep := fun _ _ hp A =>
  qLongestChain_eq_longestChain_image (isExtremalPair_flatCone hp) (cross_flatW_flatV_ne_zero hp) A

/-- `Lemma42LinearBijectionStep` holds. -/
theorem lemma42LinearBijectionStep_holds : Lemma42LinearBijectionStep := fun _ _ hp =>
  ⟨measurable_qLinearMap (cross_flatW_flatV_ne_zero hp), injective_qLinearMap (cross_flatW_flatV_ne_zero hp)⟩

/-! ## Bounds and the change of variables -/

/-- `|x i| ≤ ‖x‖` in `ℝ²`. -/
lemma abs_apply_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- `|x × y| ≤ 2 ‖x‖ ‖y‖` (named `abs_cross_le_two_mul` so that it does not clash with the sharper
`ParetoPeeling.abs_cross_le` of `Proofs/Sec2/LocalBoundedness`). -/
lemma abs_cross_le_two_mul (x y : Plane) : |cross x y| ≤ 2 * (‖x‖ * ‖y‖) := by
  have h1 : |x 0 * y 1| ≤ ‖x‖ * ‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_norm x 0) (abs_apply_le_norm y 1) (abs_nonneg _) (norm_nonneg _)
  have h2 : |x 1 * y 0| ≤ ‖x‖ * ‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_norm x 1) (abs_apply_le_norm y 0) (abs_nonneg _) (norm_nonneg _)
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  obtain ⟨h2l, h2r⟩ := abs_le.1 h2
  unfold cross
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A point of `ℝ²` whose coordinates lie in `[-r, r]` has norm at most `2r`. -/
lemma norm_le_of_abs_apply_le {z : Plane} {r : ℝ} (h0 : |z 0| ≤ r) (h1 : |z 1| ≤ r) : ‖z‖ ≤ 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h0
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  calc √(|z 0| ^ 2 + |z 1| ^ 2) ≤ √((2 * r) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    _ = 2 * r := Real.sqrt_sq (by linarith)

/-- **The rhombus**: for a basis `{w, v}` with `w × v > 0` of unit vectors and `U` bounded, `L_Q(U)`
lies in a bounded coordinate rectangle. -/
theorem exists_coordRectangle_image_qLinearMap_subset {w v : Plane} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (hc : 0 < cross w v) {U : Set Plane} (hUb : Bornology.IsBounded U) :
    ∃ B' ∈ coordRectangles, Bornology.IsBounded B' ∧ qLinearMap w v '' U ⊆ B' := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hUb
  set r := 2 * |R| / cross w v with hr
  have hbound : ∀ x ∈ U, ∀ y : Plane, ‖y‖ = 1 → |cross x y| / cross w v ≤ r ∧ |cross y x| / cross w v ≤ r :=
    fun x hx y hy => by
      have hxR : ‖x‖ ≤ |R| := (hR x hx).trans (le_abs_self R)
      have h1 := abs_cross_le_two_mul x y
      have h2 := abs_cross_le_two_mul y x
      rw [hy] at h1 h2
      exact ⟨div_le_div_of_nonneg_right (by linarith) hc.le, div_le_div_of_nonneg_right (by linarith) hc.le⟩
  refine ⟨{z | z 0 ∈ Icc (-r) r ∧ z 1 ∈ Icc (-r) r},
    ⟨_, _, ordConnected_Icc, ordConnected_Icc, Metric.isBounded_Icc _ _, Metric.isBounded_Icc _ _, rfl⟩, ?_, ?_⟩
  · exact isBounded_iff_forall_norm_le.2 ⟨2 * r, fun z hz =>
      norm_le_of_abs_apply_le (abs_le.2 ⟨hz.1.1, hz.1.2⟩) (abs_le.2 ⟨hz.2.1, hz.2.2⟩)⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [qLinearMap_apply hc.ne']
    simp only [mem_setOf_eq, pt_zero, pt_one, mem_Icc]
    have h1 := (hbound x hx v hv).1
    have h2 := (hbound x hx w hw).2
    rw [← abs_of_pos hc, ← abs_div] at h1 h2
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩

/-- **Change of variables for the intensity** under `L_Q`: for a basis `{w, v}`, `U` open and `f` admissible,
`L_*(n f(x) 1_U(x) dx) = n g(z) dz` with `g = |det L_Q|^{-1} 1_{L_Q(U)} f ∘ L_Q^{-1}`, which is non-negative,
bounded and in `L^∞_loc(ℝ²)`. -/
theorem exists_map_poissonIntensity_qLinearMap {w v : Plane} (hc : cross w v ≠ 0) {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hf : IsAdmissibleDensity U f) :
    ∃ g : Plane → ℝ, (∀ z, 0 ≤ g z) ∧ (∃ M : ℝ, ∀ z, g z ≤ M) ∧
      (∀ K : Set Plane, IsCompact K → MemLp g ⊤ (volume.restrict K)) ∧
      ∀ n : ℕ, (poissonIntensity U fun x => (n : ℝ) * f x).map (qLinearMap w v) =
        poissonIntensity Set.univ fun z => (n : ℝ) * g z := by
  set e := qLinearEquiv hc with he
  set L := qLinearMap w v with hLdef
  have hL : ⇑e.symm = L := coe_qLinearEquiv_symm hc
  let em : Plane ≃ᵐ Plane := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hem : ⇑em = L := rfl
  have hLm : Measurable L := measurable_qLinearMap hc
  have hdet : LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane) ≠ 0 := e.symm.isUnit_det'.ne_zero
  set c := |(LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane))⁻¹| with hcdef
  have hvol : Measure.map L volume = ENNReal.ofReal c • (volume : Measure Plane) := by
    rw [← hL]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hLU : L '' U = e ⁻¹' U := by rw [← hL]; exact e.image_symm_eq_preimage U
  have he_cont : Continuous e := e.toContinuousLinearEquiv.continuous
  have hLUm : MeasurableSet (L '' U) := (hLU ▸ hU.preimage he_cont).measurableSet
  have hmemLU : ∀ z, z ∈ L '' U → e z ∈ U := fun z hz => by rw [hLU] at hz; exact hz
  obtain ⟨Cf, hCf⟩ := hf.1
  set g : Plane → ℝ := fun z => c * (L '' U).indicator (fun z => f (e z)) z with hgdef
  have hind0 : ∀ z, 0 ≤ (L '' U).indicator (fun z => f (e z)) z := fun z =>
    indicator_nonneg (fun z hz => (hf.2.1 _ (hmemLU z hz)).le) z
  have hindle : ∀ z, (L '' U).indicator (fun z => f (e z)) z ≤ max Cf 0 := fun z => by
    by_cases hz : z ∈ L '' U
    · rw [indicator_of_mem hz]; exact (hCf _ (hmemLU z hz)).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz]; exact le_max_right _ _
  refine ⟨g, fun z => mul_nonneg (abs_nonneg _) (hind0 z),
    ⟨c * max Cf 0, fun z => mul_le_mul_of_nonneg_left (hindle z) (abs_nonneg _)⟩, fun K _ => ?_, fun n => ?_⟩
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

/-- `Lemma42ParallelogramStep` holds. -/
theorem lemma42ParallelogramStep_holds : Lemma42ParallelogramStep := fun _ _ hp _ hUb =>
  exists_coordRectangle_image_qLinearMap_subset (PlanarNorm.isFlatConeBasis_flatW_flatV hp).1
    (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.1 (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.2.1 hUb

/-- `Lemma42ImageIntensityStep` holds. -/
theorem lemma42ImageIntensityStep_holds : Lemma42ImageIntensityStep := fun _ _ hp _ _ hU _ hf =>
  exists_map_poissonIntensity_qLinearMap (cross_flatW_flatV_ne_zero hp) hU hf

/-- **Lemma 4.2** (`lemma:l-inf-estimate`) from Proposition 4.1
(`Prop41CompareToNDSStmt`) and Proposition 3.1 (`Prop31LongestChainStmt`): all other steps of the proof
are proved. -/
theorem lemma42_of_prop41_prop31 (h41 : Prop41CompareToNDSStmt) (h31 : Prop31LongestChainStmt.{u}) :
    Lemma42LInfEstimateStmt.{u} :=
  lemma42_of_steps h41 h31 lemma42DepthLongestChainStep_holds lemma42ChainChangeOfVariablesStep_holds
    lemma42ParallelogramStep_holds lemma42LinearBijectionStep_holds lemma42ImageIntensityStep_holds

end ParetoPeeling
