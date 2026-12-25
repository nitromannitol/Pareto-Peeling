import ParetoPeeling.Statements.Section1
import ParetoPeeling.Proofs.Sec8.ConvexHull
import ParetoPeeling.Proofs.Sec4.Comparison
import ParetoPeeling.Infra.HalfRelaxed
import ParetoPeeling.Infra.ParetoHull
import ParetoPeeling.Steps.Sec1.Cor12

/-!
# Corollary 1.1: reduction to Lemma 4.2 and Proposition 4.4 (a proof avoiding a gap of the printed proof)

Corollary 1.1 (`cor:convex-peeling`; printed proof)
is proved here from Lemma 4.2 (`Lemma42LInfEstimateStmt`) and Proposition 4.4 (`Prop44SupersolutionStmt`), both
applied only to norms WITH a boundary facet. This avoids a gap of the printed proof, which applies
Proposition 4.4 to the strictly convex `φ` itself, for which its hypothesis eq. `eq:linear-assumption` fails.

Route (ours). Let `φ_λ(x) = max(λ|x₁|, ‖x‖₂)`, `1 < λ ≤ √2` (`Cor11.stripNorm`): it has a boundary facet, and
`‖x‖ ≤ φ_λ(x) ≤ λ‖x‖`, so its flat-cone bases satisfy `1 + ⟨w_p, v_p⟩ ≤ ε_λ = 2(1 - λ⁻²)`
(`PlanarNorm.one_add_inner_le`) and `H̄_{φ_λ}(ξ) ≤ ‖ξ‖² √ε_λ / 2` (`effHamiltonian_stripNorm_le`): `H̄_{φ_λ} → 0`.
* Heights are monotone (`height_le_of_paretoHull_subset`): `𝒫_{φ_λ}(C) ⊆ conv(C) = 𝒫_φ(C)` for finite `C`
  (Corollary 2.2, `cor22`, `φ` strictly convex), so `u^{φ_λ}_{X ∩ D} ≤ u^φ_X` for every disk `D ⊆ U`.
* On a rational disk `D = B(c, ρ)` with `B̄(c, ρ) ⊆ U`, `X_n ∩ D` is a Poisson process of intensity `n f 1_D`
  (`isPoissonPointProcess_inter`); Lemma 4.2 makes its `u_*` finite and Proposition 4.4 a supersolution of
  `H̄_{φ_λ}(Du) ≥ f` in `D`. The bump `w(y) = a(ρ² - ‖y - c‖²)` is a subsolution as soon as
  `2a²ρ²√ε_λ ≤ min_{B̄(c,ρ)} f`, and `w = 0 ≤ u_*` on `∂D`; Lemma 4.4 gives `u_* ≥ w ≥ 3aρ²/4` on `B(c, ρ/2)`.
* Taking `a` large and then `λ` close to `1`, and covering a compact `K ⊆ U` by finitely many such disks, gives
  `ū_n ≥ M` on `K` for all large `n`.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

namespace Cor11

/-! ## The norms `φ_λ(x) = max(λ|x₁|, ‖x‖₂)` -/

/-- `φ_λ(x) = max(λ|x₁|, ‖x‖₂)`, the norm of Proposition 4.6 for `λ = √2`; a norm with a boundary facet for
`λ > 1` whose unit ball tends to the Euclidean disk as `λ → 1`. -/
noncomputable def stripNorm (lam : ℝ) : PlanarNorm where
  toSeminorm :=
    (normSeminorm ℝ ℝ).comp (lam • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)).toLinearMap ⊔
      normSeminorm ℝ Plane
  eq_zero_of_map_eq_zero' x hx := by
    apply norm_le_zero_iff.mp
    calc ‖x‖ = normSeminorm ℝ Plane x := rfl
      _ ≤ _ := Seminorm.le_def.mp le_sup_right x
      _ = 0 := hx

lemma stripNorm_apply {lam : ℝ} (hlam : 0 ≤ lam) (x : Plane) :
    stripNorm lam x = max (lam * |x 0|) ‖x‖ := by
  show ((normSeminorm ℝ ℝ).comp _ ⊔ normSeminorm ℝ Plane) x = _
  rw [Seminorm.sup_apply, Seminorm.comp_apply, coe_normSeminorm, coe_normSeminorm]
  simp [abs_of_nonneg hlam]

lemma abs_zero_le_norm (x : Plane) : |x 0| ≤ ‖x‖ := by
  have h := norm_sq_eq_coord x
  exact abs_le_of_sq_le_sq (by rw [h]; nlinarith [sq_nonneg (x 1)]) (norm_nonneg x)

lemma norm_le_stripNorm {lam : ℝ} (hlam : 0 ≤ lam) (x : Plane) : ‖x‖ ≤ stripNorm lam x := by
  rw [stripNorm_apply hlam]; exact le_max_right _ _

lemma stripNorm_le {lam : ℝ} (hlam : 1 ≤ lam) (x : Plane) : stripNorm lam x ≤ lam * ‖x‖ := by
  rw [stripNorm_apply (by linarith)]
  exact max_le (mul_le_mul_of_nonneg_left (abs_zero_le_norm x) (by linarith))
    (le_mul_of_one_le_left (norm_nonneg x) hlam)

/-- `φ_λ` satisfies eq. `eq:linear-assumption` for `λ > 1`: the segment `{1/λ} × [-s, s]`, `s = (1 - λ⁻²)^{1/2}`,
lies on `{φ_λ = 1}`. -/
lemma hasBoundaryFacet_stripNorm {lam : ℝ} (hlam : 1 < lam) : (stripNorm lam).HasBoundaryFacet := by
  have hl0 : 0 < lam := by linarith
  set a : ℝ := 1 / lam with hadef
  have ha : 0 < a := by positivity
  have ha1 : a < 1 := by rw [hadef, div_lt_one hl0]; exact hlam
  set s : ℝ := Real.sqrt (1 - a ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hla : lam * a = 1 := by rw [hadef]; field_simp
  refine ⟨pt a (-s), pt a s, fun h => ?_, ?_⟩
  · have := congrArg (fun x : Plane => x 1) h
    simp only [pt_one] at this
    linarith
  · rintro x ⟨θ₁, θ₂, h₁, h₂, h₁₂, rfl⟩
    show stripNorm lam (θ₁ • pt a (-s) + θ₂ • pt a s) = 1
    rw [stripNorm_apply hl0.le]
    have hx0 : (θ₁ • pt a (-s) + θ₂ • pt a s) 0 = a := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
      rw [← add_mul, h₁₂, one_mul]
    have hn : ‖θ₁ • pt a (-s) + θ₂ • pt a s‖ ≤ 1 := by
      have h := norm_sq_eq_coord (θ₁ • pt a (-s) + θ₂ • pt a s)
      rw [hx0] at h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at h
      have hθ : (θ₁ * -s + θ₂ * s) ^ 2 ≤ s ^ 2 := by
        have : θ₁ * -s + θ₂ * s = s * (θ₂ - θ₁) := by ring
        rw [this, mul_pow]
        have : (θ₂ - θ₁) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg s]
      have h1 : ‖θ₁ • pt a (-s) + θ₂ • pt a s‖ ^ 2 ≤ 1 := by rw [h]; nlinarith
      nlinarith [norm_nonneg (θ₁ • pt a (-s) + θ₂ • pt a s)]
    rw [hx0, abs_of_pos ha, hla]
    exact max_eq_left hn

/-- The term of eq. `eq:effective-hamiltonian` for unit `w, v` with `w × v > 0` and `1 + ⟨w, v⟩ ≤ ε ≤ 1` is at
most `‖ξ‖² √ε / 2`. -/
lemma term_le_of_one_add_inner_le {w v : Plane} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (hcr : 0 < cross w v)
    {ε : ℝ} (hε1 : ε ≤ 1) (hc : 1 + ⟪w, v⟫_ℝ ≤ ε) (ξ : Plane) :
    ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / |cross v w| ≤ ‖ξ‖ ^ 2 * Real.sqrt ε / 2 := by
  have hε0 : 0 ≤ ε := by
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm w v)
    rw [hw, hv, mul_one] at h2
    linarith
  have hB : 0 ≤ ‖ξ‖ ^ 2 * Real.sqrt ε / 2 := by positivity
  set T := ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ / |cross v w| with hT
  rcases le_or_gt T 0 with hT0 | hT0
  · linarith
  have hv1 : v 0 * v 0 + v 1 * v 1 = 1 := by rw [← norm_sq_eq_coord, hv, one_pow]
  have hw1 : w 0 * w 0 + w 1 * w 1 = 1 := by rw [← norm_sq_eq_coord, hw, one_pow]
  have hcross_sq : cross v w ^ 2 = 1 - ⟪w, v⟫_ℝ ^ 2 := by
    simp only [cross, inner_eq_coord]
    linear_combination (w 0 * w 0 + w 1 * w 1) * hv1 + hw1
  have hcne : cross v w ≠ 0 := by
    have : cross v w = -cross w v := by unfold cross; ring
    rw [this]; exact neg_ne_zero.mpr hcr.ne'
  have habs : 0 < |cross v w| := abs_pos.mpr hcne
  have hcm1 : -1 ≤ ⟪w, v⟫_ℝ := by nlinarith [sq_nonneg (cross v w)]
  have hc0 : ⟪w, v⟫_ℝ ≤ 0 := by linarith
  have hd2 : ‖v + w‖ ^ 2 = 2 + 2 * ⟪w, v⟫_ℝ := by
    rw [norm_add_sq_real, hv, hw, real_inner_comm]; ring
  have hnum : ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ ≤ ‖ξ‖ ^ 2 * ‖v + w‖ ^ 2 / 4 := by
    have e : ⟪ξ, v⟫_ℝ = ⟪ξ, v + w⟫_ℝ - ⟪ξ, w⟫_ℝ := by rw [inner_add_right]; ring
    have hcs : |⟪ξ, v + w⟫_ℝ| ≤ ‖ξ‖ * ‖v + w‖ := abs_real_inner_le_norm ξ (v + w)
    have hsq : ⟪ξ, v + w⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖v + w‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [e]
    nlinarith [sq_nonneg (⟪ξ, v + w⟫_ℝ - 2 * ⟪ξ, w⟫_ℝ)]
  have hNpos : 0 < ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ := by
    have := mul_pos hT0 habs
    rwa [hT, div_mul_cancel₀ _ habs.ne'] at this
  have hcs2 : ‖v + w‖ ^ 2 / 2 ≤ cross v w ^ 2 := by
    rw [hcross_sq, hd2]; nlinarith
  have hTc : T * |cross v w| = ⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ := by rw [hT, div_mul_cancel₀ _ habs.ne']
  have hT2 : T ^ 2 * cross v w ^ 2 = (⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ) ^ 2 := by
    rw [← hTc, mul_pow, sq_abs]
  have hdpos : 0 < ‖v + w‖ ^ 2 := by
    by_contra hd
    push Not at hd
    have : ‖ξ‖ ^ 2 * ‖v + w‖ ^ 2 / 4 ≤ 0 := by
      have := sq_nonneg ‖ξ‖; nlinarith
    linarith
  have hkey : T ^ 2 ≤ (‖ξ‖ ^ 2 * Real.sqrt ε / 2) ^ 2 := by
    have hsε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
    have h1 : T ^ 2 * (‖v + w‖ ^ 2 / 2) ≤ (‖ξ‖ ^ 2 * ‖v + w‖ ^ 2 / 4) ^ 2 := by
      calc T ^ 2 * (‖v + w‖ ^ 2 / 2) ≤ T ^ 2 * cross v w ^ 2 :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg T)
        _ = (⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ) ^ 2 := hT2
        _ ≤ (‖ξ‖ ^ 2 * ‖v + w‖ ^ 2 / 4) ^ 2 := pow_le_pow_left₀ hNpos.le hnum 2
    have h2 : T ^ 2 ≤ ‖ξ‖ ^ 4 * ‖v + w‖ ^ 2 / 8 := by
      have h3 : T ^ 2 * (‖v + w‖ ^ 2 / 2) ≤ (‖ξ‖ ^ 4 * ‖v + w‖ ^ 2 / 8) * (‖v + w‖ ^ 2 / 2) := by
        calc T ^ 2 * (‖v + w‖ ^ 2 / 2) ≤ (‖ξ‖ ^ 2 * ‖v + w‖ ^ 2 / 4) ^ 2 := h1
          _ = (‖ξ‖ ^ 4 * ‖v + w‖ ^ 2 / 8) * (‖v + w‖ ^ 2 / 2) := by ring
      exact le_of_mul_le_mul_right h3 (by positivity)
    calc T ^ 2 ≤ ‖ξ‖ ^ 4 * ‖v + w‖ ^ 2 / 8 := h2
      _ ≤ ‖ξ‖ ^ 4 * (2 * ε) / 8 := by
          have : ‖v + w‖ ^ 2 ≤ 2 * ε := by rw [hd2]; linarith
          have := pow_nonneg (norm_nonneg ξ) 4
          nlinarith
      _ = (‖ξ‖ ^ 2 * Real.sqrt ε / 2) ^ 2 := by rw [div_pow, mul_pow, hsε]; ring
  exact (abs_le_of_sq_le_sq' hkey hB).2

/-- `H̄_{φ_λ}(ξ) ≤ ‖ξ‖² √ε_λ / 2`, `ε_λ = 2(1 - λ⁻²)`, for `1 ≤ λ ≤ √2`. -/
lemma effHamiltonian_stripNorm_le {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ^ 2 ≤ 2) (ξ : Plane) :
    (stripNorm lam).effHamiltonian ξ ≤ ‖ξ‖ ^ 2 * Real.sqrt (2 * (1 - (1 / lam) ^ 2)) / 2 := by
  have hl0 : 0 < lam := by linarith
  have hρ : 0 < 1 / lam := by positivity
  have hinv2 : 1 / 2 ≤ (1 / lam) ^ 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hinv1 : (1 / lam) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
  have hR2 : (1 : ℝ) ^ 2 ≤ 2 * (1 / lam) ^ 2 := by linarith
  have hin : ∀ z : Plane, ‖z‖ ≤ 1 / lam → stripNorm lam z ≤ 1 := fun z hz => by
    refine (stripNorm_le h1 z).trans ?_
    rw [le_div_iff₀ hl0] at hz
    linarith
  have hout : ∀ z : Plane, stripNorm lam z ≤ 1 → ‖z‖ ≤ 1 := fun z hz =>
    (norm_le_stripNorm hl0.le z).trans hz
  have hε1 : 2 * (1 - (1 / lam) ^ 2) ≤ 1 := by linarith
  have hE : (stripNorm lam).effHamiltonianE ξ ≤
      ((‖ξ‖ ^ 2 * Real.sqrt (2 * (1 - (1 / lam) ^ 2)) / 2 : ℝ) : EReal) := by
    unfold PlanarNorm.effHamiltonianE
    refine max_le (iSup₂_le fun p hp => ?_) (EReal.coe_nonneg.mpr (by positivity))
    have hb := (stripNorm lam).isFlatConeBasis_flatW_flatV hp
    obtain ⟨hw, hv, hcr, -⟩ := (stripNorm lam).isFlatConeBasis_flatW_flatV hp
    have hc := PlanarNorm.one_add_inner_le hρ hR2 hin hout hb
    rw [one_pow, div_one] at hc
    exact EReal.coe_le_coe_iff.mpr (term_le_of_one_add_inner_le hw hv hcr hε1 (by linarith) ξ)
  have h0 : (0 : EReal) ≤ (stripNorm lam).effHamiltonianE ξ := by
    unfold PlanarNorm.effHamiltonianE; exact le_max_right _ _
  calc (stripNorm lam).effHamiltonian ξ
      ≤ ((‖ξ‖ ^ 2 * Real.sqrt (2 * (1 - (1 / lam) ^ 2)) / 2 : ℝ) : EReal).toReal :=
        EReal.toReal_le_toReal hE (ne_bot_of_le_ne_bot EReal.zero_ne_bot h0) (EReal.coe_ne_top _)
    _ = _ := EReal.toReal_coe _

/-! ## Monotonicity of heights and restriction of Poisson processes -/

/-- If `𝒫_ψ(C) ⊆ 𝒫_φ(C)` for finite `C` and `A ⊆ B`, `B` finite, the peels compare: `E^ψ_k(A) ⊆ E^φ_k(B)`. -/
lemma peel_subset {φ ψ : PlanarNorm} {A B : Set Plane} (hB : B.Finite) (hAB : A ⊆ B)
    (hP : ∀ C : Set Plane, C.Finite → paretoHull ψ C ⊆ paretoHull φ C) :
    ∀ k : ℕ, peel ψ A k ⊆ peel φ B k
  | 0 => fun _ _ => Set.mem_univ _
  | k + 1 => by
      show paretoHull ψ (A ∩ interior (peel ψ A k)) ⊆ paretoHull φ (B ∩ interior (peel φ B k))
      exact (hP _ ((hB.subset hAB).subset Set.inter_subset_left)).trans
        (paretoHull_mono φ (Set.inter_subset_inter hAB (interior_mono (peel_subset hB hAB hP k))))

lemma rescaledHeight_le_of_peel {φ ψ : PlanarNorm} {A B : Set Plane} (hB : B.Finite) (hAB : A ⊆ B)
    (hP : ∀ C : Set Plane, C.Finite → paretoHull ψ C ⊆ paretoHull φ C) (n : ℕ) (x : Plane) :
    rescaledHeight ψ n A x ≤ rescaledHeight φ n B x := by
  unfold rescaledHeight heightReal
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hle : height ψ A x ≤ height φ B x := by
    unfold height
    refine Set.encard_le_encard fun k hk => ⟨hk.1, interior_mono (peel_subset hB hAB hP k) hk.2⟩
  exact_mod_cast ENat.toNat_le_toNat hle (height_ne_top hB x)

/-- The restriction `X ∩ D` of a Poisson process of intensity `g 1_U` to a measurable `D ⊆ U` is a Poisson process
of intensity `g 1_D`. -/
lemma isPoissonPointProcess_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane}
    {U D : Set Plane} {g : Plane → ℝ} (hDU : D ⊆ U) (hD : MeasurableSet D)
    (h : IsPoissonPointProcess P X (poissonIntensity U g)) :
    IsPoissonPointProcess P (fun ω => X ω ∩ D) (poissonIntensity D g) := by
  have key : ∀ B : Set Plane, MeasurableSet B → poissonIntensity D g B = poissonIntensity U g (D ∩ B) := by
    intro B hB
    have hs : D ∩ B ∩ U = B ∩ D := by
      ext x
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨h1, h2⟩, hDU h1⟩
    rw [poissonIntensity_apply _ _ hB, poissonIntensity_apply _ _ (hD.inter hB), hs]
  have hset : ∀ (B : Set Plane) (ω : Ω), X ω ∩ D ∩ B = X ω ∩ (D ∩ B) := fun B ω => Set.inter_assoc _ _ _
  refine ⟨fun B hB hμ => ?_, fun B hB hμ => ?_, fun k B hB hμ hdisj => ?_⟩
  · simp only [hset]
    exact h.measurable_encard_inter _ (hD.inter hB) (by rwa [← key B hB])
  · simp only [hset]
    rw [key B hB]
    exact h.hasLaw_encard_inter _ (hD.inter hB) (by rwa [← key B hB])
  · simp only [hset]
    exact h.iIndepFun_encard_inter k (fun i => D ∩ B i) (fun i => hD.inter (hB i))
      (fun i => by rw [← key _ (hB i)]; exact hμ i)
      (fun i j hij => (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right)

/-! ## The bump subsolution -/

/-- The bump `w(y) = a ρ² - a ‖y - c‖²`, written as `a ρ² + (-2a)/2 ‖y - c‖²`. -/
noncomputable def bump (a ρ : ℝ) (c : Plane) (y : Plane) : ℝ := a * ρ ^ 2 + (-2 * a) / 2 * ‖y - c‖ ^ 2

lemma continuous_bump (a ρ : ℝ) (c : Plane) : Continuous (bump a ρ c) := by
  unfold bump; fun_prop

/-- A smooth `ψ` touching a differentiable `w` from above at `x₀` has the same gradient. -/
lemma gradient_eq_of_touchesFromAbove {ψ w : Plane → ℝ} {x₀ g : Plane} (hψ : IsSmoothTestFunctionAt ψ x₀)
    (hw : HasGradientAt w g x₀) (ht : TouchesFromAbove ψ w x₀) : gradient ψ x₀ = g := by
  obtain ⟨r, hr, hle, heq⟩ := ht
  have hψd := hψ.differentiableAt.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hψd hw
  have hmin : IsLocalMin (fun y => ψ y - w y) x₀ := by
    filter_upwards [Metric.closedBall_mem_nhds x₀ hr] with y hy
    have := hle y hy
    simp only [heq, sub_self]
    linarith
  have h0 := hmin.hasFDerivAt_eq_zero (hψd.sub hw)
  have : (InnerProductSpace.toDual ℝ Plane) (gradient ψ x₀) = (InnerProductSpace.toDual ℝ Plane) g :=
    sub_eq_zero.mp h0
  exact (InnerProductSpace.toDual ℝ Plane).injective this

/-- The bump is a viscosity subsolution of `H̄_{φ_λ}(Dw) ≤ f` in `D ⊆ B(c, ρ)` when `2a²ρ²√ε_λ ≤ min f`. -/
lemma bump_isViscositySubsolution {lam a ρ fmin : ℝ} {c : Plane} {D : Set Plane} {f : Plane → ℝ}
    (h1 : 1 ≤ lam) (h2 : lam ^ 2 ≤ 2) (hD : D ⊆ Metric.ball c ρ) (hf : ∀ y ∈ D, fmin ≤ f y)
    (hcond : 2 * a ^ 2 * ρ ^ 2 * Real.sqrt (2 * (1 - (1 / lam) ^ 2)) ≤ fmin) :
    IsViscositySubsolution (stripNorm lam).effHamiltonian f D (bump a ρ c) := by
  refine ⟨(continuous_bump a ρ c).continuousOn.upperSemicontinuousOn, fun x₀ hx₀ ψ hψ ht => ?_⟩
  have hg := gradient_eq_of_touchesFromAbove hψ
    (hasGradientAt_const_add_mul_norm_sub_sq (a * ρ ^ 2) (-2 * a) c x₀) ht
  rw [hg]
  refine (effHamiltonian_stripNorm_le h1 h2 _).trans ?_
  refine le_trans ?_ (hcond.trans (hf x₀ hx₀))
  have hx : ‖x₀ - c‖ ≤ ρ := by
    have := hD hx₀; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hs := Real.sqrt_nonneg (2 * (1 - (1 / lam) ^ 2))
  have hx2 : ‖x₀ - c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  nlinarith [mul_le_mul_of_nonneg_left hx2 (mul_nonneg (sq_nonneg a) hs)]

/-- **Comparison step**: on `D = B(c, ρ)`, a finite (`u^* ≤ C`), non-negative supersolution `u_*` of
`H̄_{φ_λ}(Du) ≥ f` lies above the bump (Lemma 4.4). -/
lemma bump_le_lowerHalfRelaxedLimit {lam a ρ fmin C : ℝ} {c : Plane} {f : Plane → ℝ}
    {u : ℕ → Plane → ℝ} (h44 : Lemma44ComparisonStmt) (h1 : 1 ≤ lam) (h2 : lam ^ 2 ≤ 2) (hρ : 0 < ρ)
    (hfpos : ∀ y ∈ Metric.ball c ρ, 0 < f y) (hfc : ContinuousOn f (Metric.ball c ρ))
    (hf : ∀ y ∈ Metric.ball c ρ, fmin ≤ f y)
    (hcond : 2 * a ^ 2 * ρ ^ 2 * Real.sqrt (2 * (1 - (1 / lam) ^ 2)) ≤ fmin)
    (hnonneg : ∀ n : ℕ, 1 ≤ n → ∀ y : Plane, 0 ≤ u n y) (hC : ∀ x, upperHalfRelaxedLimit u x ≤ C)
    (hsup : IsViscositySupersolutionEReal (stripNorm lam).effHamiltonian f (Metric.ball c ρ)
      (lowerHalfRelaxedLimit u)) :
    ∀ y ∈ Metric.ball c ρ, (bump a ρ c y : EReal) ≤ lowerHalfRelaxedLimit u y := by
  have hlow0 : ∀ x, (0 : EReal) ≤ lowerHalfRelaxedLimit u x :=
    le_lowerHalfRelaxedLimit_of_le fun n hn y => EReal.coe_nonneg.2 (hnonneg n hn y)
  have hlu := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u
  obtain ⟨v, hv⟩ : ∃ v : Plane → ℝ, ∀ x, (v x : EReal) = lowerHalfRelaxedLimit u x :=
    ⟨fun x => (lowerHalfRelaxedLimit u x).toReal, fun x => EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top C) ((hlu x).trans (hC x)))
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hlow0 x))⟩
  have hvfun : (fun x => (v x : EReal)) = lowerHalfRelaxedLimit u := funext hv
  have hsuperv : IsViscositySupersolution (stripNorm lam).effHamiltonian f (Metric.ball c ρ) v :=
    isViscositySupersolutionEReal_coe_iff.1 (by rw [hvfun]; exact hsup)
  have hvlsc : LowerSemicontinuousOn v (closure (Metric.ball c ρ)) := lowerSemicontinuousOn_coe_ereal_iff.1
    (by rw [hvfun]; exact (lowerSemicontinuous_lowerHalfRelaxedLimit u).lowerSemicontinuousOn _)
  have hsub := bump_isViscositySubsolution (a := a) (f := f) h1 h2 subset_rfl hf hcond
  have hbd : ∀ x ∈ frontier (Metric.ball c ρ), bump a ρ c x ≤ v x := by
    intro x hx
    rw [frontier_ball c hρ.ne', mem_sphere_iff_norm] at hx
    have : bump a ρ c x = 0 := by unfold bump; rw [hx]; ring
    rw [this]
    have h0 := hlow0 x
    rw [← hv x] at h0
    exact_mod_cast h0
  have hcmp := h44 (stripNorm lam) (Metric.ball c ρ) f Metric.isOpen_ball Metric.isBounded_ball hfpos hfc
    (bump a ρ c) v (continuous_bump a ρ c).continuousOn.upperSemicontinuousOn hvlsc hsub hsuperv hbd
  intro y hy
  rw [← hv y]
  exact_mod_cast hcmp y hy

end Cor11

open Cor11 in
/-- **Corollary 1.1** (`cor:convex-peeling`) from Lemma 4.2 and
Proposition 4.4, applied to the norms `φ_λ` (which have a boundary facet) on rational disks; this route avoids the
gap of the printed proof. -/
theorem cor11_of_lemma42_prop44 (h42 : Lemma42LInfEstimateStmt.{u}) (h44 : Prop44SupersolutionStmt.{u}) :
    Cor11ConvexPeelingStmt.{u} := by
  intro φ U f hφ hU hUb hf Ω _ P _ X hX
  have hstrict : φ.IsStrictlyConvexBall := by
    rw [PlanarNorm.IsStrictlyConvexBall, ← Set.not_nonempty_iff_eq_empty]
    exact fun h => hφ (φ.hasBoundaryFacet_iff_cornerSet_nonempty.mpr h)
  -- the norms `φ_k = φ_{λ_k}`, `λ_k = 1 + 1/(k + 2)`
  set lamk : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 3) with hlamk
  have hl1 : ∀ k, 1 < lamk k := fun k => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
    simp only [hlamk]; linarith
  have hl2 : ∀ k, lamk k ^ 2 ≤ 2 := fun k => by
    simp only [hlamk]
    have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
    have h1 : 1 / ((k : ℝ) + 3) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith
  -- rational disks
  set ctr : ℚ × ℚ → Plane := fun q => pt q.1 q.2 with hctr
  -- the almost sure event
  have hae : ∀ᵐ ω ∂P, ∀ (q : ℚ × ℚ) (ρ : ℚ) (k : ℕ), 0 < (ρ : ℝ) →
      Metric.closedBall (ctr q) ρ ⊆ U →
        IsViscositySupersolutionEReal (stripNorm (lamk k)).effHamiltonian f (Metric.ball (ctr q) ρ)
            (lowerHalfRelaxedLimit fun n => rescaledHeight (stripNorm (lamk k)) n (X n ω ∩ Metric.ball (ctr q) ρ)) ∧
          ∃ C : ℝ, limsup (fun n : ℕ => ⨆ y : Plane,
            (rescaledHeight (stripNorm (lamk k)) n (X n ω ∩ Metric.ball (ctr q) ρ) y : EReal)) atTop ≤ C := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro ρ; rw [ae_all_iff]; intro k
    by_cases hgood : 0 < (ρ : ℝ) ∧ Metric.closedBall (ctr q) ρ ⊆ U
    · obtain ⟨hρ, hsub⟩ := hgood
      have hDU : Metric.ball (ctr q) ρ ⊆ U := Metric.ball_subset_closedBall.trans hsub
      have hfD : IsAdmissibleDensity (Metric.ball (ctr q) ρ) f :=
        ⟨⟨hf.1.choose, fun x hx => hf.1.choose_spec x (hDU hx)⟩, fun x hx => hf.2.1 x (hDU hx),
          hf.2.2.mono hDU⟩
      have hXD : ∀ n : ℕ, IsPoissonPointProcess P (fun ω => X n ω ∩ Metric.ball (ctr q) ρ)
          (poissonIntensity (Metric.ball (ctr q) ρ) fun x => (n : ℝ) * f x) := fun n =>
        isPoissonPointProcess_inter hDU Metric.isOpen_ball.measurableSet (hX n)
      have hs := h44 (stripNorm (lamk k)) _ f (hasBoundaryFacet_stripNorm (hl1 k)) Metric.isOpen_ball
        Metric.isBounded_ball hfD Ω P _ hXD
      obtain ⟨C, -, hC⟩ := h42 (stripNorm (lamk k)) _ f (hasBoundaryFacet_stripNorm (hl1 k))
        Metric.isOpen_ball Metric.isBounded_ball hfD
      filter_upwards [hs, hC Ω P _ hXD] with ω h1 h2
      exact fun _ _ => ⟨h1, C, h2⟩
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hgood
  have hfin := ae_forall_finite_subset hU.measurableSet hUb hf hX
  filter_upwards [hae, hfin] with ω hω hF
  intro K hK hKU M
  -- local statement at each point of `K`
  have hloc : ∀ x ∈ K, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Metric.ball x δ,
      M ≤ rescaledHeight φ n (X n ω) y := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    -- a rational disk `B(c, ρ) ∋ x` with `B̄(c, ρ) ⊆ U` and `x ∈ B(c, ρ/2)`
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show x 0 - r / 32 < x 0 + r / 32 by linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show x 1 - r / 32 < x 1 + r / 32 by linarith)
    have hdist : dist x (ctr (q1, q2)) < r / 8 := by
      rw [dist_eq_norm]
      have h := norm_sq_eq_coord (x - ctr (q1, q2))
      simp only [hctr, PiLp.sub_apply, pt_zero, pt_one] at h
      have h0 : |x 0 - q1| < r / 32 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have h1 : |x 1 - q2| < r / 32 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have h0' := mul_self_lt_mul_self (abs_nonneg _) h0
      have h1' := mul_self_lt_mul_self (abs_nonneg _) h1
      rw [abs_mul_abs_self] at h0' h1'
      have hsq : ‖x - ctr (q1, q2)‖ ^ 2 < (r / 8) ^ 2 := by
        rw [h]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
    have hρpos : (0 : ℝ) < ρ := by linarith
    have hsubU : Metric.closedBall (ctr (q1, q2)) ρ ⊆ U := fun y hy => hball (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
      calc dist y x ≤ dist y (ctr (q1, q2)) + dist (ctr (q1, q2)) x := dist_triangle _ _ _
        _ < r := by rw [dist_comm (ctr (q1, q2)) x]; linarith)
    have hxD : dist x (ctr (q1, q2)) < ρ / 2 := by linarith
    -- `f ≥ fmin > 0` on `B̄(c, ρ)`
    obtain ⟨fmin, hfmin, hfle⟩ : ∃ fmin > 0, ∀ y ∈ Metric.closedBall (ctr (q1, q2)) ρ, fmin ≤ f y := by
      obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall (ctr (q1, q2)) ρ).exists_isMinOn
        ⟨ctr (q1, q2), Metric.mem_closedBall_self hρpos.le⟩ (hf.2.2.mono hsubU)
      exact ⟨f y₀, hf.2.1 y₀ (hsubU hy₀), fun y hy => hmin hy⟩
    -- the bump height: `a` with `3aρ²/4 = M + 1`
    set a : ℝ := 4 * (|M| + 1) / (3 * ρ ^ 2) with hadef
    have ha : 0 < a := by positivity
    -- choose `k` with `2a²ρ²√ε_k ≤ fmin`
    have htend : Tendsto (fun k : ℕ => 2 * a ^ 2 * (ρ : ℝ) ^ 2 *
        Real.sqrt (2 * (1 - (1 / lamk k) ^ 2))) atTop (𝓝 0) := by
      have hlim : Tendsto lamk atTop (𝓝 1) := by
        have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2))
        have h' : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 3)) atTop (𝓝 0) := by
          refine Tendsto.congr (fun k => ?_) h
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring_nf
        simpa [hlamk] using (tendsto_const_nhds (x := (1 : ℝ))).add h'
      have hinv : Tendsto (fun k => 1 / lamk k) atTop (𝓝 1) := by
        simpa using hlim.inv₀ one_ne_zero
      have hcont : Continuous fun s : ℝ => 2 * a ^ 2 * (ρ : ℝ) ^ 2 * Real.sqrt (2 * (1 - s ^ 2)) :=
        continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
          (continuous_const.sub (continuous_pow 2))))
      have := (hcont.tendsto 1).comp hinv
      simp only [Function.comp_def, one_pow, sub_self, mul_zero, Real.sqrt_zero] at this
      exact this
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_le_nhds hfmin)).exists
    obtain ⟨hsup, C, hC⟩ := hω (q1, q2) ρ k hρpos hsubU
    set u' : ℕ → Plane → ℝ := fun n => rescaledHeight (stripNorm (lamk k)) n (X n ω ∩ Metric.ball (ctr (q1, q2)) ρ)
    have hbump := bump_le_lowerHalfRelaxedLimit (u := u') (a := a) (fmin := fmin) (C := C) lemma44_comparison
      (hl1 k).le (hl2 k) hρpos (fun y hy => hf.2.1 y (hsubU (Metric.ball_subset_closedBall hy)))
      (hf.2.2.mono (Metric.ball_subset_closedBall.trans hsubU))
      (fun y hy => hfle y (Metric.ball_subset_closedBall hy)) hk
      (fun n _ y => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (heightReal_nonneg _ _))
      (upperHalfRelaxedLimit_le_of_limsup_le hC) hsup
    have hxball : x ∈ Metric.ball (ctr (q1, q2)) ρ := by rw [Metric.mem_ball]; linarith
    have hbx : (M : EReal) < lowerHalfRelaxedLimit u' x := by
      refine lt_of_lt_of_le ?_ (hbump x hxball)
      rw [EReal.coe_lt_coe_iff]
      have hx2 : ‖x - ctr (q1, q2)‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg hxD.le 2
      have hρ0 := hρpos.ne'
      have : a * ρ ^ 2 * (3 / 4) = |M| + 1 := by rw [hadef]; field_simp
      unfold bump
      nlinarith [le_abs_self M, mul_le_mul_of_nonneg_left hx2 ha.le]
    obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf hbx
    refine ⟨δ / 2, half_pos hδ, ⌈2 / δ⌉₊ + 1, fun n hn y hy => ?_⟩
    have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    have hninv : (n : ℝ)⁻¹ ≤ δ / 2 := by
      have h1 : (2 / δ : ℝ) ≤ n := by
        have := Nat.le_ceil (2 / δ)
        have h2 : ((⌈2 / δ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn
        linarith
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [inv_le_iff_one_le_mul₀ hnpos]
      rw [div_le_iff₀ hδ] at h1
      linarith
    have hyx : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy; linarith
    have h1 : (M : EReal) < (u' n y : EReal) := lt_of_lt_of_le hlt (relaxedInf_le_coe hn1 hyx)
    have h2 : u' n y ≤ rescaledHeight φ n (X n ω) y := by
      refine rescaledHeight_le_of_peel (hF n).1 Set.inter_subset_left (fun C hC => ?_) n y
      rw [cor22 φ hstrict C hC.isCompact]
      exact Durier.paretoHull_subset_convexHull _ hC.isCompact
    exact (EReal.coe_lt_coe_iff.mp h1).le.trans h2
  -- finite subcover of `K`
  choose! δ hδ N hN using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (δ x))
    (fun x hx => Metric.ball_mem_nhds x (hδ x hx))
  refine eventually_atTop.mpr ⟨t.sup N, fun n hn y hy => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (hcover hy)
  exact hN x (htK x hxt) n (le_trans (Finset.le_sup hxt) hn) y hyx

end ParetoPeeling
