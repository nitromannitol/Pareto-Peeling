import ParetoPeeling.Steps.Sec6.Prop61
import ParetoPeeling.Steps.Sec2.Prop21
import ParetoPeeling.Proofs.Sec6.ConeReduction
import ParetoPeeling.Proofs.Sec4.LInfEstimate
import ParetoPeeling.Proofs.Sec3.LongestChain
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Proofs.Sec2.Duality

/-! # Proposition 6.1 (`prop:conditional-supersolution`): proofs of the steps

Proofs of the steps of `ParetoPeeling.Steps.Sec6.Prop61` (Section 6.3),
and

* `prop61 : LongestChainBoxInput → Prop61ConditionalSupersolutionStmt` — Proposition 6.1, from the literature input
  `LongestChainBoxInput` (through Proposition 3.1, `prop31_of_input`) alone; Theorem 2.1 (`thm21`), Proposition 2.1
  (`prop21_of_thm21`), Proposition 2.6 (`prop26`), the no-ties step of Proposition 3.1 (`prop31NoTiesStep_holds`)
  and the mapping theorem for `L_{Q_p}` (`lemma42LinearBijectionStep_holds`) are proved.

Notation: `p ∈ 𝒩*`, `(w, v) = (w_p, v_p)`, `J = w × v > 0`, `L = L_{Q_p}`, `L(x) = (x × v / J, w × x / J)`. In
cross-product coordinates `int(Q_p) = {v × z < 0 < w × z}` and `int(𝒬_p) = {v × z > 0, w × z > 0}`
(`ConeReduction.mem_interior_flatCone_of_cross`, `ConeReduction.mem_interior_facetCone_of_cross`).
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal InnerProductSpace Pointwise

namespace ParetoPeeling

universe u

/-! ## The choice of `p` -/

/-- `Prop61CornerChoiceStep` from Proposition 2.6 (finiteness of `H̄_φ`): a positive value of `H̄_φ(ξ)` is a positive
term `⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p|`; if both factors are negative, `-p ∈ 𝒩*` has `w_{-p} = -w_p`,
`v_{-p} = -v_p` (eq. `eq:negation-thing`). -/
theorem prop61CornerChoiceStep_of_prop26 (h26 : Prop26ContinuityStmt) : Prop61CornerChoiceStep := by
  intro φ ξ hH
  have htop := (h26 φ).1 ξ
  have hbot : φ.effHamiltonianE ξ ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) (PlanarNorm.zero_le_effHamiltonianE ξ)
  have hE : φ.effHamiltonianE ξ = ((φ.effHamiltonian ξ : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  set T : Plane → ℝ := fun p =>
    ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| with hT
  have hdef : φ.effHamiltonianE ξ = max (⨆ p ∈ φ.cornerSet, ((T p : ℝ) : EReal)) 0 := rfl
  have hpos : (0 : EReal) < φ.effHamiltonianE ξ := by rw [hE]; exact EReal.coe_pos.2 hH
  rw [hdef] at hpos
  have hS : (0 : EReal) < ⨆ p ∈ φ.cornerSet, ((T p : ℝ) : EReal) := by
    rcases lt_max_iff.1 hpos with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  obtain ⟨p, hp0⟩ := lt_iSup_iff.1 hS
  obtain ⟨hp, hTp⟩ := lt_iSup_iff.1 hp0
  have hTp' : 0 < T p := EReal.coe_pos.1 hTp
  have hTle : T p ≤ φ.effHamiltonian ξ := by
    have h1 : ((T p : ℝ) : EReal) ≤ φ.effHamiltonianE ξ := by
      rw [hdef]
      exact le_max_of_le_left (le_iSup₂_of_le p hp le_rfl)
    rw [hE] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  have habs : |cross (φ.flatV p) (φ.flatW p)| = cross (φ.flatW p) (φ.flatV p) := by
    rw [cross_comm, abs_neg, abs_of_pos hJ]
  have hTeq : T p = ⟪ξ, φ.flatW p⟫_ℝ * ⟪ξ, φ.flatV p⟫_ℝ / cross (φ.flatW p) (φ.flatV p) := by
    simp only [hT, habs, mul_comm]
  have hprod : 0 < ⟪ξ, φ.flatW p⟫_ℝ * ⟪ξ, φ.flatV p⟫_ℝ := by
    have h := mul_pos hTp' hJ
    rwa [hTeq, div_mul_cancel₀ _ hJ.ne'] at h
  rcases lt_trichotomy 0 ⟪ξ, φ.flatW p⟫_ℝ with hw | hw | hw
  · refine ⟨p, hp, hw, by nlinarith, hTeq ▸ hTle⟩
  · rw [← hw, zero_mul] at hprod
    exact absurd hprod (lt_irrefl _)
  · have hv : ⟪ξ, φ.flatV p⟫_ℝ < 0 := by nlinarith
    obtain ⟨hwn, hvn⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
    refine ⟨-p, PlanarNorm.neg_mem_cornerSet_iff.2 hp, ?_, ?_, ?_⟩
    · rw [hwn, inner_neg_right]; linarith
    · rw [hvn, inner_neg_right]; linarith
    · rw [hwn, hvn, inner_neg_right, inner_neg_right, cross_neg_left, cross_neg_right, neg_neg, neg_mul_neg,
        ← hTeq]
      exact hTle

/-! ## The points `y_1, y_2^±` -/

/-- `Prop61ConePointsStep`: with `a = ⟨ξ, w⟩ > 0`, `b = ⟨ξ, v⟩ > 0`, take `e_1 = w + v`, `e_2 = 2a v - b w`,
`e_3 = 2b w - a v`, for which `⟨ξ, e_1⟩ = a + b`, `⟨ξ, e_2⟩ = ⟨ξ, e_3⟩ = ab`. -/
theorem prop61ConePointsStep_holds : Prop61ConePointsStep := by
  intro φ p hp ξ ha hb
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  refine ⟨w + v, (2 * ⟪ξ, w⟫_ℝ) • v - ⟪ξ, v⟫_ℝ • w, (2 * ⟪ξ, v⟫_ℝ) • w - ⟪ξ, w⟫_ℝ • v, ?_, ?_, ?_,
    fun τ hτ => ⟨?_, ?_, ?_⟩⟩
  · rw [inner_add_right]; linarith
  · rw [inner_sub_right, inner_smul_right, inner_smul_right]; nlinarith [mul_pos ha hb]
  · rw [inner_sub_right, inner_smul_right, inner_smul_right]; nlinarith [mul_pos ha hb]
  · refine ConeReduction.mem_interior_flatCone_of_cross hp ?_ ?_
    · have e : cross v (τ • (w + v)) = -(τ * cross w v) := by
        simp only [cross, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [e]; linarith [mul_pos hτ hJ]
    · have e : cross w (τ • (w + v)) = τ * cross w v := by
        simp only [cross, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [e]; exact mul_pos hτ hJ
  · refine ConeReduction.mem_interior_facetCone_of_cross hp ?_ ?_
    · have e : cross v (τ • ((2 * ⟪ξ, w⟫_ℝ) • v - ⟪ξ, v⟫_ℝ • w)) = τ * ⟪ξ, v⟫_ℝ * cross w v := by
        simp only [cross, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [e]; exact mul_pos (mul_pos hτ hb) hJ
    · have e : cross w (τ • ((2 * ⟪ξ, w⟫_ℝ) • v - ⟪ξ, v⟫_ℝ • w)) = τ * (2 * ⟪ξ, w⟫_ℝ) * cross w v := by
        simp only [cross, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [e]; exact mul_pos (mul_pos hτ (by linarith)) hJ
  · rw [Set.mem_neg]
    refine ConeReduction.mem_interior_facetCone_of_cross hp ?_ ?_
    · have e : cross v (-(τ • ((2 * ⟪ξ, v⟫_ℝ) • w - ⟪ξ, w⟫_ℝ • v))) = τ * (2 * ⟪ξ, v⟫_ℝ) * cross w v := by
        simp only [cross, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [e]; exact mul_pos (mul_pos hτ (by linarith)) hJ
    · have e : cross w (-(τ • ((2 * ⟪ξ, v⟫_ℝ) • w - ⟪ξ, w⟫_ℝ • v))) = τ * ⟪ξ, w⟫_ℝ * cross w v := by
        simp only [cross, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [e]; exact mul_pos (mul_pos hτ ha) hJ

/-! ## Lemma 6.3 for a general flat cone -/

/-- `Prop61ForcePeelStep` from the dynamic programming principle (Proposition 2.1): the proof of
`lemma63Corrected_of_steps` with `int(Q_p)` in place of `(0, ∞)²`. The induction runs along a
strict `int(Q_p)`-chain, ordered by the functional `c ↦ -(v × c)`, which increases along `int(Q_p)`; the empty chain
uses lower semicontinuity of `u_A` in the direction `-(w + v) ∈ -int(Q_p)`. -/
theorem prop61ForcePeelStep_of_dpp (hdpp : Prop21DPPStmt) : Prop61ForcePeelStep := by
  have hD := lemma63FourConeDPPStep_of_dpp hdpp
  have hL := lemma63LowerSemicontinuityStep_holds
  intro φ A hA p hp z x hzx y₁ y₂p y₂m hy hmin
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  have hQc := φ.flatCone_eq_setOf_cross hp
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  set u := height φ A with hu
  set Q := interior (φ.flatCone p) with hQdef
  have hux : u x ≠ ⊤ := height_ne_top hA x
  -- the dynamic programming step at a point `ζ` of the parallelogram, the cone `ζ - int(Q_p)` served by `y`
  have step : ∀ ζ, ConeLE (φ.flatCone p) z ζ → ConeLE (φ.flatCone p) ζ x → ∀ y : Plane, ζ - y ∈ Q →
      min (u y + A.indicator (fun _ => (1 : ℕ∞)) y) (u x + 1) ≤ u ζ := by
    intro ζ hzζ hζx y hy'
    obtain ⟨h1, h2, h3⟩ := hy ζ hzζ hζx
    have hbig : ∀ y', u x + 1 ≤ u y' → min (u y + A.indicator (fun _ => (1 : ℕ∞)) y) (u x + 1) ≤
        u y' + A.indicator (fun _ => (1 : ℕ∞)) y' :=
      fun y' h => (min_le_right _ _).trans (h.trans le_self_add)
    refine hD φ A hA ζ p hp _ y₁ y y₂p y₂m h1 ?_ h2 h3 (hbig y₁ (hmin.trans (min_le_left _ _)))
      (min_le_left _ _) (hbig y₂p (hmin.trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hbig y₂m (hmin.trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [mem_vadd_set_iff_sub_mem, Set.mem_neg, neg_sub]
    exact hy'
  -- the empty chain, by lower semicontinuity at `z`
  have base : ∀ ζ, ConeLE (φ.flatCone p) z ζ → ConeLE (φ.flatCone p) ζ x → min (u z) (u x + 1) ≤ u ζ := by
    intro ζ hzζ hζx
    obtain ⟨t, ht, hzt⟩ := hL φ A hA z (-(w + v))
    have hzζ' : ζ - z ∈ φ.flatCone p := hzζ
    rw [hQc] at hzζ'
    have hmem : ζ - (z + t • -(w + v)) ∈ Q := by
      refine ConeReduction.mem_interior_flatCone_of_cross hp ?_ ?_
      · have e : cross v (ζ - (z + t • -(w + v))) = cross v (ζ - z) - t * cross w v := by
          simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
        rw [e]; linarith [hzζ'.1, mul_pos ht hJ]
      · have e : cross w (ζ - (z + t • -(w + v))) = cross w (ζ - z) + t * cross w v := by
          simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
        rw [e]; linarith [hzζ'.2, mul_pos ht hJ]
    exact (min_le_min_right _ (hzt.trans le_self_add)).trans (step ζ hzζ hζx _ hmem)
  -- `-(v × ·)` increases strictly along `int(Q_p)`
  have hQlt : ∀ c c' : Plane, ConeLE Q c c' → cross v c' < cross v c := by
    intro c c' h
    have h' := (ConeReduction.cross_of_mem_interior_flatCone hp h).1
    have e : cross v (c' - c) = cross v c' - cross v c := by simp only [cross, PiLp.sub_apply]; ring
    linarith
  have key : ∀ n : ℕ, ∀ C : Finset Plane, C.card = n →
      (↑C : Set Plane) ⊆ {c | ConeLE Q z c ∧ ConeLE Q c x} ∩ A →
      IsChain (ConeLE Q) (↑C : Set Plane) → ∀ ζ, ConeLE (φ.flatCone p) z ζ → ConeLE (φ.flatCone p) ζ x →
      (∀ c ∈ C, ConeLE Q c ζ) → min (u z + n) (u x + 1) ≤ u ζ := by
    intro n
    induction n with
    | zero =>
      intro C _ _ _ ζ hzζ hζx _
      simpa using base ζ hzζ hζx
    | succ n ih =>
      intro C hC hCA hch ζ hzζ hζx hlt
      have hne : C.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨c, hcC, hcmin⟩ := Finset.exists_min_image C (fun c : Plane => cross v c) hne
      have hcA := hCA hcC
      have hbelow : ∀ c' ∈ C.erase c, ConeLE Q c' c := by
        intro c' hc'
        obtain ⟨hne', hc'C⟩ := Finset.mem_erase.1 hc'
        rcases hch hc'C hcC hne' with h | h
        · exact h
        · exact absurd (hcmin c' hc'C) (not_le.2 (hQlt c c' h))
      have hcz : ConeLE (φ.flatCone p) z c := interior_subset hcA.1.1
      have hcx : ConeLE (φ.flatCone p) c x := interior_subset hcA.1.2
      have ih' := ih (C.erase c) (by rw [Finset.card_erase_of_mem hcC, hC]; rfl)
        (fun c' hc' => hCA (Finset.mem_of_mem_erase hc'))
        (hch.mono (fun c' hc' => Finset.mem_of_mem_erase hc')) c hcz hcx hbelow
      have hstep := step ζ hzζ hζx c (hlt c hcC)
      rw [Set.indicator_of_mem hcA.2] at hstep
      refine le_trans ?_ hstep
      refine le_min ?_ (min_le_right _ _)
      calc min (u z + ((n + 1 : ℕ) : ℕ∞)) (u x + 1) ≤ min (u z + n + 1) (u x + 1 + 1) :=
            min_le_min (by push_cast; rw [add_assoc]) le_self_add
        _ = min (u z + n) (u x + 1) + 1 := min_add_add_right _ _ _
        _ ≤ u c + 1 := by gcongr
  -- conclusion
  have hxx : ConeLE (φ.flatCone p) x x := by
    show x - x ∈ φ.flatCone p
    rw [sub_self]
    exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
  have hcap : ∀ k : ℕ∞, min k (u x + 1) ≤ u x → k ≤ u x := by
    intro k hk
    rcases min_le_iff.1 hk with h | h
    · exact h
    · exact absurd ((ENat.add_one_le_iff hux).1 h) (lt_irrefl _)
  have hzx' : u z ≤ u x := hcap _ (by simpa using key 0 ∅ rfl (by simp) (by simp) x hzx hxx (by simp))
  rw [← add_tsub_cancel_of_le hzx']
  gcongr
  refine iSup_le fun C => iSup_le fun hCS => iSup_le fun hch => ?_
  have hfin : C.Finite := hA.subset (hCS.trans Set.inter_subset_right)
  rw [hfin.encard_eq_coe_toFinset_card]
  refine ENat.le_sub_of_add_le_left (height_ne_top hA z) (hcap _ ?_)
  exact key _ hfin.toFinset rfl (by simpa using hCS) (by simpa using hch) x hzx hxx fun c hc =>
    (hCS ((Set.Finite.mem_toFinset hfin).1 hc)).1.2

/-! ## Strict chains and the image process -/

/-- `Prop61StrictChainStep`: a component-wise chain of `L(A)` without ties is strictly increasing in both
coordinates, and `L(c') - L(c) ∈ (0, ∞)²` means `c' - c ∈ int(Q_p)`. -/
theorem prop61StrictChainStep_holds : Prop61StrictChainStep := by
  intro φ p hp A S B hNT hB
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  have hc : cross w v ≠ 0 := hJ.ne'
  set L := qLinearMap w v with hL
  have hinj : Function.Injective L := injective_qLinearMap hc
  have hstrict : ∀ c c' : Plane, L c 0 < L c' 0 → L c 1 < L c' 1 →
      ConeLE (interior (φ.flatCone p)) c c' := by
    intro c c' h0 h1
    rw [hL, qLinearMap_apply hc, qLinearMap_apply hc] at h0 h1
    simp only [pt_zero, pt_one] at h0 h1
    rw [div_lt_div_iff_of_pos_right hJ] at h0 h1
    refine ConeReduction.mem_interior_flatCone_of_cross hp ?_ ?_
    · have e : cross v (c' - c) = cross c v - cross c' v := by simp only [cross, PiLp.sub_apply]; ring
      rw [e]; linarith
    · have e : cross w (c' - c) = cross w c' - cross w c := by simp only [cross, PiLp.sub_apply]; ring
      rw [e]; linarith
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hch => ?_
  have hCimg : L '' (A ∩ L ⁻¹' C) = C := by
    rw [image_inter_preimage, inter_eq_right.2 fun y hy => (hC hy).1]
  rw [← hCimg, hinj.encard_image]
  refine le_iSup_of_le (A ∩ L ⁻¹' C)
    (le_iSup_of_le (fun c hc => ⟨hB (hC hc.2).2, hc.1⟩) (le_iSup_of_le ?_ le_rfl))
  intro c hc c' hc' hne
  have hne' : L c ≠ L c' := hinj.ne hne
  have h0 : L c 0 ≠ L c' 0 := fun h => hne' (hNT _ ⟨c, hc.1, rfl⟩ _ ⟨c', hc'.1, rfl⟩ (Or.inl h))
  have h1 : L c 1 ≠ L c' 1 := fun h => hne' (hNT _ ⟨c, hc.1, rfl⟩ _ ⟨c', hc'.1, rfl⟩ (Or.inr h))
  rcases hch hc.2 hc'.2 hne' with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · exact Or.inl (hstrict c c' (lt_of_le_of_ne h0' h0) (lt_of_le_of_ne h1' h1))
  · exact Or.inr (hstrict c' c (lt_of_le_of_ne h0' (Ne.symm h0)) (lt_of_le_of_ne h1' (Ne.symm h1)))

/-- `Prop61ImageIntensityStep`: the change of variables of `exists_map_poissonIntensity_qLinearMap` (Lemma 4.2), with
the density `g = |det L^{-1}| 1_{L(U)} f ∘ L^{-1}` made explicit and `|det L^{-1}| = w × v` (the matrix of
`L^{-1} : z ↦ z_1 w + z_2 v` has columns `w, v`). -/
theorem prop61ImageIntensityStep_holds : Prop61ImageIntensityStep := by
  intro φ p hp U f hU hf
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  have hc : cross w v ≠ 0 := hJ.ne'
  set e := qLinearEquiv hc with he
  set L := qLinearMap w v with hLdef
  have hL : ⇑e.symm = L := coe_qLinearEquiv_symm hc
  let em : Plane ≃ᵐ Plane := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hem : ⇑em = L := rfl
  have hLm : Measurable L := measurable_qLinearMap hc
  have hdet : LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane) ≠ 0 := e.symm.isUnit_det'.ne_zero
  have hdete : LinearMap.det (e : Plane →ₗ[ℝ] Plane) = cross w v := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, he, qLinearEquiv_apply, cross]
    ring
  set c := |(LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane))⁻¹| with hcdef
  have hcval : c = cross w v := by
    rw [hcdef, LinearEquiv.det_coe_symm, inv_inv, hdete, abs_of_pos hJ]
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
    ⟨c * max Cf 0, fun z => mul_le_mul_of_nonneg_left (hindle z) (abs_nonneg _)⟩, fun K _ => ?_, ?_,
    fun n => ?_⟩
  · have hmeas : AEMeasurable ((L '' U).indicator (fun z => f (e z))) (volume.restrict K) :=
      (aemeasurable_indicator_iff hLUm).2
        ((hf.2.2.comp he_cont.continuousOn fun z hz => hmemLU z hz).aemeasurable hLUm)
    refine memLp_top_of_bound ((hmeas.const_mul c).aestronglyMeasurable) (c * max Cf 0)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hind0 z))]
    exact mul_le_mul_of_nonneg_left (hindle z) (abs_nonneg _)
  · intro z hz
    have hzLU : z ∈ L '' U := by rw [hLU]; exact hz
    show c * (L '' U).indicator (fun z => f (e z)) z = cross w v * f (z 0 • w + z 1 • v)
    rw [indicator_of_mem hzLU, hcval]
    rfl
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

/-! ## Calculus -/

/-- The derivative of `t ↦ ψ(x₀ + t e)` at `0` is `⟨Dψ(x₀), e⟩`. -/
lemma hasDerivAt_line {ψ : Plane → ℝ} {x₀ : Plane} (hψ : DifferentiableAt ℝ ψ x₀) (e : Plane) :
    HasDerivAt (fun t : ℝ => ψ (x₀ + t • e)) ⟪gradient ψ x₀, e⟫_ℝ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x₀ + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x₀
  have h2 : HasFDerivAt ψ (InnerProductSpace.toDual ℝ Plane (gradient ψ x₀)) (x₀ + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hψ.hasGradientAt.hasFDerivAt
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h2.comp_hasDerivAt (0 : ℝ) h1

/-- `Prop61AscentStep`: the slope `τ⁻¹ (ψ(x₀ + τ e) - ψ(x₀))` tends to `⟨Dψ(x₀), e⟩ > 0` as `τ → 0⁺`. -/
theorem prop61AscentStep_holds : Prop61AscentStep := by
  intro ψ x₀ e hψ he
  have hlim := (hasDerivAt_line hψ e).tendsto_slope_zero_right
  filter_upwards [hlim.eventually (lt_mem_nhds he), self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [inv_pos.2 htpos']

/-- `Prop61SlopeStep`: the slope `ζ⁻¹ (ψ(x₀ - ζ d) - ψ(x₀))` is at most `-κ` and tends to `-⟨Dψ(x₀), d⟩`. -/
theorem prop61SlopeStep_holds : Prop61SlopeStep := by
  intro ψ x₀ d κ hψ hev
  have hlim := (hasDerivAt_line hψ (-d)).tendsto_slope_zero_right
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (ψ (x₀ + (0 + t) • -d) - ψ (x₀ + (0 : ℝ) • -d)) ≤ -κ := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    have htpos' : (0 : ℝ) < t := htpos
    have e1 : x₀ + (0 + t) • -d = x₀ - t • d := by rw [zero_add, smul_neg, ← sub_eq_add_neg]
    have e2 : x₀ + (0 : ℝ) • -d = x₀ := by rw [zero_smul, add_zero]
    rw [e1, e2, smul_eq_mul, inv_mul_le_iff₀ htpos']
    linarith
  have h := le_of_tendsto hlim hle
  rw [inner_neg_right] at h
  linarith

/-! ## Half-relaxed limits -/

/-- `Prop61HalfRelaxedTransferStep`: for `c < u_*(x₀ - h)` and `ε > 0`, the relaxed infimum at `x₀ - h` exceeds `c`
on some `δ₁`-neighbourhood, and the relaxed infimum at `x₀` over a smaller neighbourhood is below
`a + min(ε/3, θ)`, which provides `n` and `x` with `u_n(x) < a + min(ε/3, θ)`; then
`c < u_n(x - h) ≤ u_n(x) - K + ε/3 < a - K + ε`. -/
theorem prop61HalfRelaxedTransferStep_holds : Prop61HalfRelaxedTransferStep := by
  intro u x₀ h a K θ hθ hx₀ H
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc => ?_
  rw [EReal.coe_le_coe_iff]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, hc'⟩ := exists_lt_relaxedInf hc
  obtain ⟨η, hη, hev⟩ := H (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set δ := min (min δ₁ η) ((N : ℝ) + 1)⁻¹ with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ hη) (inv_pos.2 (by positivity))
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hδN : δ ≤ ((N : ℝ) + 1)⁻¹ := min_le_right _ _
  have hm : 0 < min (ε / 3) θ := lt_min (by positivity) hθ
  have hlt : relaxedInf u δ x₀ < ((a + min (ε / 3) θ : ℝ) : EReal) := by
    refine (relaxedInf_le_lowerHalfRelaxedLimit hδpos).trans_lt ?_
    rw [hx₀, EReal.coe_lt_coe_iff]
    linarith
  simp only [relaxedInf, iInf_lt_iff] at hlt
  obtain ⟨n, hn1, y, hy, hyu⟩ := hlt
  rw [EReal.coe_lt_coe_iff] at hyu
  have hnorm := norm_nonneg (y - x₀)
  have hinv0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hnN : N ≤ n := by
    have := succ_le_of_inv_le hn1 (by linarith)
    omega
  have hyη : y ∈ Metric.closedBall x₀ η := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  have hstep := hN n hnN y hyη (by linarith [min_le_right (ε / 3) θ])
  have hcy : (c : EReal) < u n (y - h) := by
    refine hc'.trans_le (relaxedInf_le_coe hn1 ?_)
    rw [show y - h - (x₀ - h) = y - x₀ by abel]
    linarith
  rw [EReal.coe_lt_coe_iff] at hcy
  linarith [min_le_left (ε / 3) θ]

/-- `Prop61NeedThisToForcePeelsStep`: eventually `ū_n(y) > a + θ > ū_n(x)`, so `u_{A_n}(x) < u_{A_n}(y)` in `ℕ`. -/
theorem prop61NeedThisToForcePeelsStep_holds : Prop61NeedThisToForcePeelsStep := by
  intro φ A hA y a θ hy
  obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf hy
  filter_upwards [eventually_one_le_and_inv_le hδ] with n hn
  obtain ⟨hn1, hnδ⟩ := hn
  intro x hx
  have hyn : a + θ < rescaledHeight φ n (A n) y := by
    have h := hlt.trans_le (relaxedInf_le_coe (u := fun n => rescaledHeight φ n (A n)) hn1 (x := y) (y := y)
      (by simpa using hnδ))
    exact EReal.coe_lt_coe_iff.1 h
  have hlt' : rescaledHeight φ n (A n) x < rescaledHeight φ n (A n) y := hx.trans hyn
  simp only [rescaledHeight, heightReal] at hlt'
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  have hnat : (height φ (A n) x).toNat < (height φ (A n) y).toNat := by
    exact_mod_cast lt_of_mul_lt_mul_left hlt' hn0.le
  rw [← ENat.coe_toNat (height_ne_top (hA n) x), ← ENat.coe_toNat (height_ne_top (hA n) y)]
  exact_mod_cast Nat.succ_le_of_lt hnat

/-! ## Geometry of the rectangle -/

/-- `Prop61BoxStep`: in the coordinates `L(c) = (c × v / J, w × c / J)`, a point of `B'` is at distance at least
`ζ s (b, a)` from the corners `L(x)` and `L(x - ζd) = L(x) - ζ (b, a)` of `L(R)` when `L(x)` is within `ζ s / 2`
of `L(x₀)`, which `|y × v|, |w × y| ≤ 2 ‖y‖` and `‖x - x₀‖ ≤ η = ζ s J min(a, b) / 4` ensure. -/
theorem prop61BoxStep_holds : Prop61BoxStep := by
  intro φ p hp x₀ a b s ζ ha hb hs hζ
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  have hbasis := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  set J := cross w v with hJdef
  have hc : J ≠ 0 := hJ.ne'
  have hLapp : ∀ x : Plane, qLinearMap w v x = pt (cross x v / J) (cross w x / J) := qLinearMap_apply hc
  have hdivJ : ∀ P Q R : ℝ, P / J - Q ≤ R / J → P - Q * J ≤ R := fun P Q R h => by
    have := (le_div_iff₀ hJ).1 h
    rwa [sub_mul, div_mul_cancel₀ _ hc] at this
  have hdivJ' : ∀ P Q R : ℝ, R / J ≤ P / J - Q → R ≤ P - Q * J := fun P Q R h => by
    have := (div_le_iff₀ hJ).1 h
    rwa [sub_mul, div_mul_cancel₀ _ hc] at this
  set η := ζ * s * J * min a b / 4 with hη
  have hηpos : 0 < η := div_pos (mul_pos (mul_pos (mul_pos hζ hs) hJ) (lt_min ha hb)) (by norm_num)
  have hma : ζ * s * J * min a b ≤ ζ * s * J * a :=
    mul_le_mul_of_nonneg_left (min_le_left a b) (mul_pos (mul_pos hζ hs) hJ).le
  have hmb : ζ * s * J * min a b ≤ ζ * s * J * b :=
    mul_le_mul_of_nonneg_left (min_le_right a b) (mul_pos (mul_pos hζ hs) hJ).le
  have hsa : 0 < ζ * s * J * a := mul_pos (mul_pos (mul_pos hζ hs) hJ) ha
  have hsb : 0 < ζ * s * J * b := mul_pos (mul_pos (mul_pos hζ hs) hJ) hb
  refine ⟨η, hηpos, ?_, ?_⟩
  · intro x hx c hcB
    simp only [mem_preimage, rect, mem_setOf_eq, hLapp, PiLp.sub_apply, PiLp.smul_apply, pt_zero, pt_one,
      smul_eq_mul] at hcB
    obtain ⟨h1, h2, h3, h4⟩ := hcB
    have h1' := hdivJ _ _ _ h1
    have h2' := hdivJ' _ _ _ h2
    have h3' := hdivJ _ _ _ h3
    have h4' := hdivJ' _ _ _ h4
    have hxx₀ : ‖x - x₀‖ ≤ η := by rw [← dist_eq_norm]; exact hx
    have hv1 := abs_le.1 ((abs_cross_le_two_mul (x - x₀) v).trans
      (by rw [hbasis.2.1, mul_one]; linarith : 2 * (‖x - x₀‖ * ‖v‖) ≤ 2 * η))
    have hw1 := abs_le.1 ((abs_cross_le_two_mul w (x - x₀)).trans
      (by rw [hbasis.1, one_mul]; linarith : 2 * (‖w‖ * ‖x - x₀‖) ≤ 2 * η))
    have E5 : cross (x - x₀) v = cross x v - cross x₀ v := by simp only [cross, PiLp.sub_apply]; ring
    have E6 : cross w (x - x₀) = cross w x - cross w x₀ := by simp only [cross, PiLp.sub_apply]; ring
    refine ⟨ConeReduction.mem_interior_flatCone_of_cross hp ?_ ?_,
      ConeReduction.mem_interior_flatCone_of_cross hp ?_ ?_⟩
    · have E : cross v (c - (x - ζ • (b • w + a • v))) = cross x v - cross c v - ζ * b * J := by
        simp only [hJdef, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [E]; linarith
    · have E : cross w (c - (x - ζ • (b • w + a • v))) = cross w c - cross w x + ζ * a * J := by
        simp only [hJdef, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [E]; linarith
    · have E : cross v (x - c) = cross c v - cross x v := by simp only [cross, PiLp.sub_apply]; ring
      rw [E]; linarith
    · have E : cross w (x - c) = cross w x - cross w c := by simp only [cross, PiLp.sub_apply]; ring
      rw [E]; linarith
  · intro z hz
    simp only [rect, mem_setOf_eq, hLapp, PiLp.sub_apply, PiLp.smul_apply, pt_zero, pt_one, smul_eq_mul] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    have hx₀ : x₀ = (cross x₀ v / J) • w + (cross w x₀ / J) • v := eq_cross_div_smul_add hc x₀
    have hdiff : z 0 • w + z 1 • v - x₀ = (z 0 - cross x₀ v / J) • w + (z 1 - cross w x₀ / J) • v := by
      conv_lhs => rw [hx₀]
      simp only [sub_smul]
      abel
    have hsb' : 0 ≤ ζ * s * b := (mul_pos (mul_pos hζ hs) hb).le
    have hsa' : 0 ≤ ζ * s * a := (mul_pos (mul_pos hζ hs) ha).le
    have hζb : 0 ≤ ζ * b := (mul_pos hζ hb).le
    have hζa : 0 ≤ ζ * a := (mul_pos hζ ha).le
    rw [Metric.mem_closedBall, dist_eq_norm, hdiff]
    calc ‖(z 0 - cross x₀ v / J) • w + (z 1 - cross w x₀ / J) • v‖
        ≤ ‖(z 0 - cross x₀ v / J) • w‖ + ‖(z 1 - cross w x₀ / J) • v‖ := norm_add_le _ _
      _ = |z 0 - cross x₀ v / J| + |z 1 - cross w x₀ / J| := by
          rw [norm_smul, norm_smul, hbasis.1, hbasis.2.1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
      _ ≤ ζ * b + ζ * a :=
          add_le_add (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      _ = ζ * (a + b) := by ring

/-- `Prop61ParallelogramStep`: `x - c = α' w + β' v` and `c - z = α w + β v` with non-negative coefficients add up
to `x - z = b w + a v`, so `α' ≤ b`, `β' ≤ a`, and `‖x - c‖ ≤ α' + β'`. -/
theorem prop61ParallelogramStep_holds : Prop61ParallelogramStep := by
  intro φ p hp a b z c x hxz hzc hcx
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  have hbasis := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  obtain ⟨α, β, hα, hβ, hcz⟩ := hzc
  obtain ⟨α', β', hα', hβ', hxc⟩ := hcx
  have hsum : x - z = (α + α') • φ.flatW p + (β + β') • φ.flatV p := by
    rw [show x - z = (x - c) + (c - z) by abel, hxc, hcz, add_smul, add_smul]
    abel
  obtain ⟨h1, h2⟩ := eq_of_smul_add_smul_eq hJ.ne' (hsum.symm.trans hxz)
  rw [hxc]
  calc ‖α' • φ.flatW p + β' • φ.flatV p‖ ≤ ‖α' • φ.flatW p‖ + ‖β' • φ.flatV p‖ := norm_add_le _ _
    _ = α' + β' := by
        rw [norm_smul, norm_smul, hbasis.1, hbasis.2.1, Real.norm_of_nonneg hα', Real.norm_of_nonneg hβ',
          mul_one, mul_one]
    _ ≤ a + b := by linarith

/-! ## Proposition 6.1 -/

/-- **Proposition 6.1** (`prop:conditional-supersolution`):
from the literature input `LongestChainBoxInput` (Proposition 3.1 through `prop31_of_input`); all
other ingredients are proved. -/
theorem prop61 (hin : LongestChainBoxInput) : Prop61ConditionalSupersolutionStmt.{u} :=
  prop61_of_steps (prop31_of_input hin) prop31NoTiesStep_holds lemma42LinearBijectionStep_holds
    (prop61CornerChoiceStep_of_prop26 prop26) prop61ConePointsStep_holds
    (prop61ForcePeelStep_of_dpp (prop21_of_thm21 thm21)) prop61StrictChainStep_holds
    prop61ImageIntensityStep_holds prop61AscentStep_holds prop61SlopeStep_holds
    prop61HalfRelaxedTransferStep_holds prop61NeedThisToForcePeelsStep_holds prop61BoxStep_holds
    prop61ParallelogramStep_holds

end ParetoPeeling
