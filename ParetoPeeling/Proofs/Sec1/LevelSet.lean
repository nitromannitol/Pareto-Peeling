import ParetoPeeling.Steps.Sec1.Cor13
import ParetoPeeling.Proofs.Sec2.Durier

/-!
# Corollary 1.3: proofs of the steps

Proofs of the steps of `ParetoPeeling.Steps.Sec1.Cor13` (Corollary 1.3, `cor:level-set`)
and the corrected candidate
`cor13Corrected : Thm11ParetoConvergenceStmt → Cor13LevelSetCorrectedCandidateStmt`.

* `cor13LevelSetSolutionStep`. A viscosity supersolution of `H̄_φ(Dv) ≥ f` with `f > 0`
  has no local minimum in `U`: the constant `v(x₀)` would touch `v` from below at `x₀`, giving
  `f(x₀) ≤ H̄_φ(0) = 0`. This gives the absence of fattening and, with the boundary condition and the
  compactness of `Ū`, `ū > 0` in `U`, i.e. `E_0 = U`. For `v(x, t) = ū(x) - t` and a test function `ψ` touching `v`
  at `(x₀, t₀)`: `ψ_t(x₀, t₀) = -1` (`t ↦ ψ(x₀, t) - v(x₀, t)` has a local extremum at `t₀`), and
  `x ↦ ψ(x, t₀) + t₀` touches `ū` at `x₀`; so `√f ψ_t + √(H̄_φ(Dψ)) = √(H̄_φ(Dψ)) - √f` has the sign of
  `H̄_φ(Dψ) - f`.
* `cor13HausdorffStep`. The new ingredient is `LevelSet.peel_succ_subset_interior`: for finite `A`,
  `E_{k+1}(A) ⊆ int(E_k(A))`, from `LevelSet.paretoHull_subset_interior_paretoHull` (the interior of the Pareto hull
  of a compact set is Pareto convex: `𝒫(B) ⊆ int 𝒫(C)` for compact `B ⊆ int 𝒫(C)`), which combines the necessity of
  the closed flat cones and closed half-planes (`Durier.not_mem_paretoHull_of_flatCone`,
  `Durier.not_mem_paretoHull_of_halfplane`) with Theorem 2.1 (`thm21`). Hence `u_A ≥ k - 1` on `E_k(A)`: the peel
  `E_k`, and not only its interior `{u_A ≥ k}`, is controlled by the height function. The Hausdorff convergence then
  follows from the uniform convergence and the compactness of `Ū` at every level `t > 0` with
  `{x ∈ Ū | ū(x) ≥ t} ⊆ closure E_t`.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace Pointwise ENNReal ContDiff

namespace ParetoPeeling

universe u

namespace LevelSet

variable {φ : PlanarNorm}

/-! ## Pareto convexity of the interior of a Pareto hull, and the peels -/

/-- If `x ∈ 𝒫(B)` with `B` compact, then every closed flat cone `x + Q_p`, `p ∈ 𝒩*`, meets `B`. -/
lemma exists_sub_mem_flatCone_of_mem_paretoHull {B : Set Plane} (hB : IsCompact B) {x p : Plane}
    (hp : p ∈ φ.cornerSet) (hx : x ∈ paretoHull φ B) : ∃ b ∈ B, b - x ∈ φ.flatCone p := by
  by_contra h
  exact Durier.not_mem_paretoHull_of_flatCone φ hB hp (fun b hb hbx => h ⟨b, hb, hbx⟩) hx

/-- If `x ∈ 𝒫(B)` with `B` compact, then every closed half-plane `x + H_v` meets `B`. -/
lemma exists_sub_mem_halfspace_of_mem_paretoHull {B : Set Plane} (hB : IsCompact B) {x : Plane}
    (v : Plane) (hx : x ∈ paretoHull φ B) : ∃ b ∈ B, b - x ∈ halfspace v := by
  by_cases hv : v = 0
  · obtain ⟨b, hb, -⟩ := hx (x + pt 1 0) (by simpa using pt_one_zero_ne_zero)
    exact ⟨b, hb, by simp [halfspace, hv]⟩
  · by_contra h
    have hpu : perp (-perp v) = v := by
      rw [show -perp v = (-1 : ℝ) • perp v by rw [neg_one_smul], perp_smul, Durier.perp_perp, smul_neg,
        neg_one_smul, neg_neg]
    have hu : -perp v ≠ 0 := by
      intro h0
      apply hv
      rw [← hpu, h0]
      simpa using perp_smul 0 (0 : Plane)
    refine Durier.not_mem_paretoHull_of_halfplane φ hB hu (fun b hb => ?_) hx
    rw [cross_eq_inner_perp, hpu]
    exact not_le.1 fun hle => h ⟨b, hb, hle⟩

/-- **The interior of a Pareto hull is Pareto convex**: if `B` and `C` are compact and `B ⊆ int(𝒫(C))`, then
`𝒫(B) ⊆ int(𝒫(C))`. A point `x ∈ 𝒫(B)` sees a point `b ∈ B` in each closed flat cone `x + Q_p` and in each closed
half-plane; by Theorem 2.1 at `b ∈ int(𝒫(C))`, `C` meets `b + int(Q_p) ⊆ x + int(Q_p)` and the corresponding open
half-planes, so `x ∈ int(𝒫(C))` by Theorem 2.1 again. -/
theorem paretoHull_subset_interior_paretoHull {B C : Set Plane} (hB : IsCompact B) (hC : IsCompact C)
    (hBC : B ⊆ interior (paretoHull φ C)) : paretoHull φ B ⊆ interior (paretoHull φ C) := by
  intro x hx
  have hdur := (thm21 φ C hC).1
  rw [hdur x]
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨b, hb, hbx⟩ := exists_sub_mem_flatCone_of_mem_paretoHull hB hp hx
    obtain ⟨c, hcC, hc⟩ := Set.nonempty_iff_ne_empty.2 (((hdur b).1 (hBC hb)).1 p hp)
    rw [mem_vadd_set_iff_sub_mem] at hc
    refine Set.nonempty_iff_ne_empty.1 ⟨c, hcC, ?_⟩
    rw [mem_vadd_set_iff_sub_mem]
    convert (isConvexCone_flatCone φ p).add_mem_interior hbx hc using 1
    abel
  · obtain ⟨b, hb, hbx⟩ := exists_sub_mem_halfspace_of_mem_paretoHull hB (perp q) hx
    obtain ⟨c, hcC, hc⟩ := Set.nonempty_iff_ne_empty.2 (((hdur b).1 (hBC hb)).2 q hq)
    rw [mem_vadd_set_iff_sub_mem] at hc
    refine Set.nonempty_iff_ne_empty.1 ⟨c, hcC, ?_⟩
    rw [mem_vadd_set_iff_sub_mem]
    convert (isConvexCone_halfspace (perp q)).add_mem_interior hbx hc using 1
    abel

/-- **The peels are strictly nested**: for finite `A`, `E_{k+1}(A) ⊆ int(E_k(A))`. -/
theorem peel_succ_subset_interior {A : Set Plane} (hA : A.Finite) (k : ℕ) :
    peel φ A (k + 1) ⊆ interior (peel φ A k) := by
  cases k with
  | zero => simp
  | succ j =>
    show paretoHull φ (A ∩ interior (peel φ A (j + 1))) ⊆ interior (paretoHull φ (A ∩ interior (peel φ A j)))
    exact paretoHull_subset_interior_paretoHull (hA.subset inter_subset_left).isCompact
      (hA.subset inter_subset_left).isCompact inter_subset_right

/-- On the peel `E_{j+2}(A)` of a finite set, the height is at least `j + 1`. -/
lemma le_heightReal_of_mem_peel {A : Set Plane} (hA : A.Finite) {x : Plane} {j : ℕ}
    (hx : x ∈ peel φ A (j + 2)) : (j + 1 : ℝ) ≤ heightReal φ A x := by
  have h := (mem_interior_peel_iff_le_height A x (by omega : 1 ≤ j + 1)).1
    (peel_succ_subset_interior hA (j + 1) hx)
  rw [← natCast_toNat_height hA x, Nat.cast_le] at h
  simp only [heightReal]
  exact_mod_cast h

/-- A point of height at least `k ≥ 1` lies in `int(E_k(A)) ⊆ E_k(A)`. -/
lemma mem_peel_of_le_heightReal {A : Set Plane} (hA : A.Finite) {x : Plane} {k : ℕ} (hk : 1 ≤ k)
    (hx : (k : ℝ) ≤ heightReal φ A x) : x ∈ peel φ A k := by
  have h : k ≤ (height φ A x).toNat := by simp only [heightReal] at hx; exact_mod_cast hx
  have h' : (k : ℕ∞) ≤ height φ A x := by rw [← natCast_toNat_height hA x]; exact_mod_cast h
  exact interior_subset ((mem_interior_peel_iff_le_height A x hk).2 h')

/-- For `A ⊆ U` finite and `U` Pareto efficient, the peels `E_{j+2}(A)` lie in `U`. -/
lemma mem_of_mem_peel {U : Set Plane} (hPE : IsParetoEfficient φ U) {A : Set Plane} (hA : A.Finite)
    (hAU : A ⊆ U) {x : Plane} {j : ℕ} (hx : x ∈ peel φ A (j + 2)) : x ∈ U := by
  have h1 : x ∈ interior (peel φ A 1) :=
    interior_peel_antitone A (by omega : 1 ≤ j + 1) (peel_succ_subset_interior hA (j + 1) hx)
  rw [peel_one] at h1
  have h2 := interior_mono (paretoHull_mono φ (hAU.trans subset_closure)) h1
  rwa [show interior (paretoHull φ (closure U)) = U from hPE] at h2

/-! ## The deterministic part: eq. `eq:level-set`, `E_0 = U`, no fattening -/

/-- `H̄_φ(0) = 0`. -/
lemma effHamiltonian_zero (φ : PlanarNorm) : φ.effHamiltonian 0 = 0 := by
  have h : φ.effHamiltonianE 0 = 0 := by
    rw [PlanarNorm.effHamiltonianE]
    refine max_eq_right (iSup₂_le fun p _ => ?_)
    simp
  simp [PlanarNorm.effHamiltonian, h]

/-- A viscosity supersolution of `H̄_φ(Dv) ≥ f` with `f > 0` in `U` has no local minimum in `U`: the constant
`v(x₀)` would touch `v` from below at `x₀`, and `f(x₀) ≤ H̄_φ(0) = 0`. -/
lemma false_of_isLocalMin {U : Set Plane} {f v : Plane → ℝ} (hf : ∀ x ∈ U, 0 < f x)
    (hv : IsViscositySupersolution φ.effHamiltonian f U v) {x₀ : Plane} (hx₀ : x₀ ∈ U) {r : ℝ}
    (hr : 0 < r) (hmin : ∀ y ∈ Metric.closedBall x₀ r, v x₀ ≤ v y) : False := by
  have h := hv.2 x₀ hx₀ (fun _ => v x₀) ⟨univ, univ_mem, contDiffOn_const⟩ ⟨r, hr, hmin, rfl⟩
  have hg : gradient (fun _ : Plane => v x₀) x₀ = 0 := by simp [gradient]
  rw [hg, effHamiltonian_zero] at h
  exact absurd h (not_le.2 (hf x₀ hx₀))

/-- A viscosity supersolution of `H̄_φ(Dv) ≥ f` with `f > 0` in the open set `U` attains no minimum over `U` at a
point of `U`. -/
lemma false_of_forall_le {U : Set Plane} {f v : Plane → ℝ} (hU : IsOpen U) (hf : ∀ x ∈ U, 0 < f x)
    (hv : IsViscositySupersolution φ.effHamiltonian f U v) {x₀ : Plane} (hx₀ : x₀ ∈ U)
    (hmin : ∀ y ∈ U, v x₀ ≤ v y) : False := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  exact false_of_isLocalMin hf hv hx₀ hr fun y hy => hmin y (hsub hy)

/-- A viscosity solution of the Dirichlet problem eq. `eq:eikonal` in a bounded open set is positive in `U`. -/
lemma pos_of_isViscositySolutionDirichlet {U : Set Plane} {f ū : Plane → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : ∀ x ∈ U, 0 < f x)
    (hū : IsViscositySolutionDirichlet φ.effHamiltonian f U ū) {x : Plane} (hx : x ∈ U) : 0 < ū x := by
  have hsup := hū.2.1.2.2
  obtain ⟨m, hmK, hm⟩ := hUb.isCompact_closure.exists_isMinOn ⟨x, subset_closure hx⟩ hū.1
  have hm' : ∀ y ∈ U, ū m ≤ ū y := fun y hy => isMinOn_iff.1 hm y (subset_closure hy)
  have hmU : m ∉ U := fun hmU => false_of_forall_le hU hf hsup hmU hm'
  have hm0 : ū m = 0 := hū.2.2 m (by rw [hU.frontier_eq]; exact ⟨hmK, hmU⟩)
  by_contra hle
  rw [not_lt] at hle
  exact false_of_forall_le hU hf hsup hx fun y hy => by linarith [hm' y hy]

/-- `v(x, t) = ū(x) - t` is continuous on `U × (0, ∞)` if `ū` is continuous on `U`. -/
lemma continuousOn_levelSetFunction {U : Set Plane} {ū : Plane → ℝ} (hcont : ContinuousOn ū U) :
    ContinuousOn (levelSetFunction ū) (spaceTimeDomain U) := by
  have h : ContinuousOn (fun z : Plane × ℝ => ū z.1) (spaceTimeDomain U) :=
    hcont.comp continuous_fst.continuousOn fun z hz => (mem_prod.1 hz).1
  exact h.sub continuous_snd.continuousOn

/-- A space-time test function `ψ` at `(x₀, t₀)` gives the spatial test function `x ↦ ψ(x, t₀) + t₀` at `x₀`. -/
lemma isSmoothTestFunctionAt_slice {ψ : Plane × ℝ → ℝ} {x₀ : Plane} {t₀ : ℝ}
    (hψ : IsSpaceTimeTestFunctionAt ψ (x₀, t₀)) :
    IsSmoothTestFunctionAt (fun x => ψ (x, t₀) + t₀) x₀ := by
  obtain ⟨V, hV, hψV⟩ := hψ
  have hslice : ContDiff ℝ ∞ (fun x : Plane => (x, t₀)) := contDiff_id.prodMk contDiff_const
  refine ⟨(fun x : Plane => (x, t₀)) ⁻¹' V, hslice.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
  exact (hψV.comp hslice.contDiffOn (mapsTo_preimage _ V)).add contDiffOn_const

/-- The gradient of the spatial test function `x ↦ ψ(x, t₀) + t₀` is the spatial gradient `Dψ(x₀, t₀)`. -/
lemma gradient_slice (ψ : Plane × ℝ → ℝ) (x₀ : Plane) (t₀ : ℝ) :
    gradient (fun x => ψ (x, t₀) + t₀) x₀ = spatialGradient ψ (x₀, t₀) := by
  simp only [gradient, spatialGradient, fderiv_add_const]

/-- If `t ↦ ψ(x₀, t) - (ū(x₀) - t)` has a local extremum at `t₀`, then `ψ_t(x₀, t₀) = -1`. -/
lemma timeDerivative_eq_neg_one {ψ : Plane × ℝ → ℝ} {ū : Plane → ℝ} {x₀ : Plane} {t₀ : ℝ}
    (hψ : IsSpaceTimeTestFunctionAt ψ (x₀, t₀))
    (hext : IsLocalExtr (fun t => ψ (x₀, t) - (ū x₀ - t)) t₀) : timeDerivative ψ (x₀, t₀) = -1 := by
  obtain ⟨V, hV, hψV⟩ := hψ
  have hd : DifferentiableAt ℝ ψ (x₀, t₀) := (hψV.contDiffAt hV).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun t : ℝ => (x₀, t)) t₀ :=
    (differentiableAt_const x₀).prodMk differentiableAt_id
  have h1 : HasDerivAt (fun t => ψ (x₀, t)) (timeDerivative ψ (x₀, t₀)) t₀ := (hd.comp t₀ hc).hasDerivAt
  have h2 := h1.sub ((hasDerivAt_id' t₀).const_sub (ū x₀))
  have := hext.hasDerivAt_eq_zero h2
  linarith

/-- `(x₀, t) ∈ B̄((x₀, t₀), r)` for `|t - t₀| ≤ r`. -/
lemma mem_closedBall_prod_left {x₀ : Plane} {t₀ t r : ℝ} (ht : t ∈ Metric.closedBall t₀ r) :
    ((x₀, t) : Plane × ℝ) ∈ Metric.closedBall (x₀, t₀) r := by
  rw [Metric.mem_closedBall, Prod.dist_eq]
  simp only [dist_self]
  rw [max_eq_right dist_nonneg]
  exact ht

/-- `(y, t₀) ∈ B̄((x₀, t₀), r)` for `|y - x₀| ≤ r`. -/
lemma mem_closedBall_prod_right {x₀ y : Plane} {t₀ r : ℝ} (hy : y ∈ Metric.closedBall x₀ r) :
    ((y, t₀) : Plane × ℝ) ∈ Metric.closedBall (x₀, t₀) r := by
  rw [Metric.mem_closedBall, Prod.dist_eq]
  simp only [dist_self]
  rw [max_eq_left dist_nonneg]
  exact hy

/-- `v(x, t) = ū(x) - t` is a viscosity subsolution of eq. `eq:level-set` if `ū` is a viscosity subsolution of
`H̄_φ(Dū) ≤ f`. -/
lemma isLevelSetViscositySubsolution {U : Set Plane} {f ū : Plane → ℝ} (hcont : ContinuousOn ū U)
    (hsub : IsViscositySubsolution φ.effHamiltonian f U ū) :
    IsLevelSetViscositySubsolution φ.effHamiltonian f U (levelSetFunction ū) := by
  refine ⟨(continuousOn_levelSetFunction hcont).upperSemicontinuousOn, ?_⟩
  rintro ⟨x₀, t₀⟩ ⟨hx₀, -⟩ ψ hψ ⟨r, hr, hle, heq⟩
  simp only [levelSetFunction_apply] at heq
  have hmin : IsLocalMin (fun t => ψ (x₀, t) - (ū x₀ - t)) t₀ :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds t₀ hr) fun t ht => by
      have h1 := hle _ (mem_closedBall_prod_left ht)
      simp only [levelSetFunction_apply] at h1
      show ψ (x₀, t₀) - (ū x₀ - t₀) ≤ ψ (x₀, t) - (ū x₀ - t)
      linarith
  have htd := timeDerivative_eq_neg_one hψ (Or.inl hmin)
  have hH := hsub.2 x₀ hx₀ _ (isSmoothTestFunctionAt_slice hψ) ⟨r, hr, fun y hy => by
    have h1 := hle _ (mem_closedBall_prod_right (t₀ := t₀) hy)
    simp only [levelSetFunction_apply] at h1
    show ū y ≤ ψ (y, t₀) + t₀
    linarith, by show ψ (x₀, t₀) + t₀ = ū x₀; linarith⟩
  rw [gradient_slice] at hH
  show Real.sqrt (f x₀) * timeDerivative ψ (x₀, t₀) +
    Real.sqrt (φ.effHamiltonian (spatialGradient ψ (x₀, t₀))) ≤ 0
  rw [htd]
  have := Real.sqrt_le_sqrt hH
  linarith

/-- `v(x, t) = ū(x) - t` is a viscosity supersolution of eq. `eq:level-set` if `ū` is a viscosity supersolution of
`H̄_φ(Dū) ≥ f`. -/
lemma isLevelSetViscositySupersolution {U : Set Plane} {f ū : Plane → ℝ} (hcont : ContinuousOn ū U)
    (hsup : IsViscositySupersolution φ.effHamiltonian f U ū) :
    IsLevelSetViscositySupersolution φ.effHamiltonian f U (levelSetFunction ū) := by
  refine ⟨(continuousOn_levelSetFunction hcont).lowerSemicontinuousOn, ?_⟩
  rintro ⟨x₀, t₀⟩ ⟨hx₀, -⟩ ψ hψ ⟨r, hr, hle, heq⟩
  simp only [levelSetFunction_apply] at heq
  have hmax : IsLocalMax (fun t => ψ (x₀, t) - (ū x₀ - t)) t₀ :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds t₀ hr) fun t ht => by
      have h1 := hle _ (mem_closedBall_prod_left ht)
      simp only [levelSetFunction_apply] at h1
      show ψ (x₀, t) - (ū x₀ - t) ≤ ψ (x₀, t₀) - (ū x₀ - t₀)
      linarith
  have htd := timeDerivative_eq_neg_one hψ (Or.inr hmax)
  have hH := hsup.2 x₀ hx₀ _ (isSmoothTestFunctionAt_slice hψ) ⟨r, hr, fun y hy => by
    have h1 := hle _ (mem_closedBall_prod_right (t₀ := t₀) hy)
    simp only [levelSetFunction_apply] at h1
    show ψ (y, t₀) + t₀ ≤ ū y
    linarith, by show ψ (x₀, t₀) + t₀ = ū x₀; linarith⟩
  rw [gradient_slice] at hH
  show 0 ≤ Real.sqrt (f x₀) * timeDerivative ψ (x₀, t₀) +
    Real.sqrt (φ.effHamiltonian (spatialGradient ψ (x₀, t₀)))
  rw [htd]
  have := Real.sqrt_le_sqrt hH
  linarith

/-! ## Hausdorff convergence from uniform convergence: auxiliary lemmas -/

/-- `ū_n(x) = u_n(x) / √n`. -/
lemma rescaledHeight_eq_div_sqrt (n : ℕ) (A : Set Plane) (y : Plane) :
    rescaledHeight φ n A y = heightReal φ A y / Real.sqrt n := by
  rw [rescaledHeight, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), inv_mul_eq_div]

/-- Compactness: if `{x ∈ Ū | ū(x) ≥ t} ⊆ K`, then for every `ε > 0` there is `δ > 0` such that every `x ∈ Ū` with
`ū(x) > t - δ` is at distance `< ε` from `K`. -/
lemma exists_pos_forall_infEDist_lt {U K : Set Plane} {ū : Plane → ℝ} {t : ℝ} (hU : IsCompact (closure U))
    (hcont : ContinuousOn ū (closure U)) (hreg : {x ∈ closure U | t ≤ ū x} ⊆ K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closure U, t - δ < ū x → Metric.infEDist x K < ε := by
  set T := {x ∈ closure U | ε ≤ Metric.infEDist x K}
  have hT : IsCompact T := hU.inter_right (isClosed_le continuous_const Metric.continuous_infEDist)
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · refine ⟨1, one_pos, fun x hx _ => not_le.1 fun h => ?_⟩
    have : x ∈ T := ⟨hx, h⟩
    rw [hT0] at this
    simp at this
  · obtain ⟨m, hmT, hm⟩ := hT.exists_isMaxOn hTne (hcont.mono fun x hx => hx.1)
    have hmt : ū m < t := not_le.1 fun hle => by
      have h0 := Metric.infEDist_zero_of_mem (hreg ⟨hmT.1, hle⟩)
      have := hmT.2
      rw [h0] at this
      exact absurd this (not_le.2 hε)
    refine ⟨t - ū m, by linarith, fun x hx hlt => not_le.1 fun h => ?_⟩
    have := isMaxOn_iff.1 hm x ⟨hx, h⟩
    linarith

/-- Arithmetic of the upper bound: from `u > s t - 2`, `s δ > 4` and `s > 0`, `u / s > t - δ / 2`. -/
lemma sub_half_lt_div {h s t δ : ℝ} (hs : 0 < s) (hδs : 4 < s * δ) (hh : s * t - 2 < h) :
    t - δ / 2 < h / s := by
  rw [lt_div_iff₀ hs]
  linarith [show (t - δ / 2) * s = s * t - s * δ / 2 by ring]

end LevelSet

open LevelSet

/-- **Step `Cor13LevelSetSolutionStep`**. -/
theorem cor13LevelSetSolutionStep : Cor13LevelSetSolutionStep := by
  intro φ U f ū hU hUb hf hū
  have hcU : ContinuousOn ū U := hū.2.1.1
  refine ⟨⟨continuousOn_levelSetFunction hcU, isLevelSetViscositySubsolution hcU hū.2.1.2.1,
    isLevelSetViscositySupersolution hcU hū.2.1.2.2⟩, ?_, ?_⟩
  · rw [geometricFlow_eq]
    ext x
    simp only [mem_setOf_eq, and_iff_left_iff_imp]
    exact pos_of_isViscositySolutionDirichlet hU hUb hf.2.1 hū
  · intro t _
    refine eq_empty_iff_forall_notMem.2 fun x₀ hx₀ => ?_
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
    have hx₀' := hsub (Metric.mem_closedBall_self hr.le)
    refine false_of_isLocalMin hf.2.1 hū.2.1.2.2 hx₀'.1 hr fun y hy => ?_
    have hy' := hsub hy
    simp only [levelSetFunction_apply, mem_setOf_eq] at hx₀' hy'
    linarith [hx₀'.2, hy'.2]

/-- **Step `Cor13HausdorffStep`** (at the levels `t > 0` with
`{x ∈ Ū | ū(x) ≥ t} ⊆ closure E_t`). -/
theorem cor13HausdorffStep : Cor13HausdorffStep := by
  intro φ U ū A t hUb hPE hcont hfin hAU hconv ht hreg
  have hKc : IsCompact (closure U) := hUb.isCompact_closure
  have hEU : geometricFlow U ū t ⊆ U := fun x hx => hx.1
  unfold TendstoHausdorff
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- the upper bound: points of `Ū` with `ū > t - δ` are `ε`-close to `closure E_t`
  obtain ⟨δ, hδ, hδK⟩ := exists_pos_forall_infEDist_lt hKc hcont hreg hε
  -- the lower bound: a finite `ε`-net of `closure E_t` made of points of `E_t`
  have hKcpt : IsCompact (closure (geometricFlow U ū t)) :=
    hKc.of_isClosed_subset isClosed_closure (closure_mono hEU)
  obtain ⟨F, hFE, hFfin, hFcov⟩ := hKcpt.elim_finite_subcover_image (b := geometricFlow U ū t)
    (c := fun z => Metric.eball z ε) (fun z _ => Metric.isOpen_eball) fun y hy => by
      obtain ⟨z, hz, hyz⟩ := EMetric.mem_closure_iff.1 hy ε hε
      exact mem_iUnion₂.2 ⟨z, hz, Metric.mem_eball.2 hyz⟩
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 := Metric.tendstoUniformlyOn_iff.1 hconv (δ / 2) (half_pos hδ)
  have hev3 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ F, z ∈ peel φ (A n) ⌊Real.sqrt n * t⌋₊ :=
    (Filter.eventually_all_finite hFfin).2 fun z hz => by
      have hzE := hFE hz
      have hzt : t < ū z := by
        have h := hzE.2
        simp only [levelSetFunction_apply, sub_pos] at h
        exact h
      have hlt := (hconv.tendsto_at (subset_closure (hEU hzE))).eventually (lt_mem_nhds hzt)
      filter_upwards [hlt, hs.eventually_ge_atTop (1 / t)] with n hn hn1
      have hsn : 0 < Real.sqrt n := lt_of_lt_of_le (one_div_pos.2 ht) hn1
      have hk1 : 1 ≤ ⌊Real.sqrt n * t⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one]; rwa [div_le_iff₀ ht] at hn1)
      refine mem_peel_of_le_heightReal (hfin n) hk1 ?_
      rw [rescaledHeight_eq_div_sqrt, lt_div_iff₀ hsn] at hn
      calc (⌊Real.sqrt n * t⌋₊ : ℝ) ≤ Real.sqrt n * t := Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) ht.le)
        _ ≤ heightReal φ (A n) z := by linarith
  filter_upwards [hev1, hev3, hs.eventually_gt_atTop (4 / δ), hs.eventually_ge_atTop (2 / t)]
    with n h1 h3 h4 h5
  have hsn : 0 < Real.sqrt n := lt_trans (div_pos (by norm_num) hδ) h4
  have hδs : 4 < Real.sqrt n * δ := (div_lt_iff₀ hδ).1 h4
  have hk2 : 2 ≤ ⌊Real.sqrt n * t⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_ofNat]; rwa [div_le_iff₀ ht] at h5)
  show Metric.hausdorffEDist (closure (peel φ (A n) ⌊Real.sqrt n * t⌋₊)) (closure (geometricFlow U ū t)) ≤ ε
  rw [Metric.hausdorffEDist_closure_left]
  refine Metric.hausdorffEDist_le_of_infEDist (fun x hx => ?_) (fun y hy => ?_)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk2
    rw [hj] at hx
    have hxU := mem_of_mem_peel hPE (hfin n) (hAU n) hx
    have hxh := le_heightReal_of_mem_peel (hfin n) hx
    have hfl := Nat.lt_floor_add_one (Real.sqrt n * t)
    rw [hj] at hfl
    push_cast at hfl
    have hres : t - δ / 2 < rescaledHeight φ n (A n) x := by
      rw [rescaledHeight_eq_div_sqrt]
      exact sub_half_lt_div hsn hδs (by linarith)
    have hd := h1 x (subset_closure hxU)
    rw [Real.dist_eq, abs_lt] at hd
    exact (hδK x (subset_closure hxU) (by linarith [hd.1, hd.2])).le
  · obtain ⟨z, hzF, hyz⟩ := mem_iUnion₂.1 (hFcov hy)
    exact (Metric.infEDist_le_edist_of_mem (h3 z hzF)).trans (Metric.mem_eball.1 hyz).le

/-- **Corollary 1.3, corrected candidate** (`cor:level-set`),
from Theorem 1.1: the deterministic part (eq. `eq:level-set`, `E_0 = U`, no fattening) and the almost sure
Hausdorff convergence `closure E^{(n)}_{⌊√n t⌋} → closure E_t` at every level `t > 0` with
`closure E_t = {x ∈ Ū | ū(x) ≥ t}`. -/
theorem cor13Corrected (h11 : Thm11ParetoConvergenceStmt.{u}) : Cor13LevelSetCorrectedCandidateStmt.{u} :=
  cor13Corrected_of_steps h11 cor13LevelSetSolutionStep cor13HausdorffStep

end ParetoPeeling
