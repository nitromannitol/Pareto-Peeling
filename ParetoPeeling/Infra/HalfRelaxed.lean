import ParetoPeeling.Defs.Viscosity

/-! # Half-relaxed limits: semicontinuity, bounds and uniform convergence

Standard facts on the Barles-Perthame upper and lower half-relaxed limits `u^*`, `u_*` of a sequence `(u_n)` (paper
eqs. `eq:upper-half-relaxed`, `eq:lower-half-relaxed`), used in the
proof of Theorem 1.1, where the paper refers to Bardi-Capuzzo-Dolcetta, Chapter 5. They
are proved here, not cited.

* `upperSemicontinuous_upperHalfRelaxedLimit`, `lowerSemicontinuous_lowerHalfRelaxedLimit`: `u^*` is upper and `u_*`
  lower semicontinuous on `ℝ²`, as `EReal`-valued functions. The inequality `u_* ≤ u^*` is
  `lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit` of `ParetoPeeling.Defs.Viscosity`.
* `upperHalfRelaxedLimit_le_of_limsup_le`, `le_lowerHalfRelaxedLimit_of_le`: `u^* ≤ c` if
  `limsup_n sup_{ℝ²} u_n ≤ c` (the form of Lemma 4.2), and `u_* ≥ a` if `u_n ≥ a` for all `n ≥ 1`.
* `continuousOn_of_halfRelaxedLimit_eq`, `tendstoUniformlyOn_of_halfRelaxedLimit_eq`: if `u^* = u_* = g` with `g`
  real-valued on a compact set `K`, then `g` is continuous on `K` and `u_n → g` uniformly on `K` ("if").
* `upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn`, `lowerHalfRelaxedLimit_eq_of_tendstoUniformlyOn`: conversely,
  if `u_n → g` uniformly on a neighborhood of `x` and `g` is continuous at `x`, then `u^*(x) = u_*(x) = g(x)`
  ("only if").

**On the converse.** The definitions of `ParetoPeeling.Defs.Viscosity` take the supremum (infimum) over all
`y ∈ ℝ²` near `x`, so at a point `x ∈ ∂U` the half-relaxed limits see the values of `u_n` outside `Ū`, and uniform
convergence on `Ū` alone does not determine them there (`u_n = 1_{ℝ² \ Ū}` converges uniformly to `0` on `Ū`, while
`u^* = 1` on `∂U`). The converse is therefore stated with uniform convergence on a neighborhood of the point. The
direction used in the proof of Theorem 1.1 ("if") holds on an arbitrary compact set, in particular on `K = Ū`.
-/

open Filter Set Topology Metric

namespace ParetoPeeling

variable {u : ℕ → Plane → ℝ}

/-! ## The approximating suprema and infima -/

/-- The supremum `sup {u_n(y) | ‖y - x‖ + n⁻¹ ≤ δ}` (over `n ≥ 1`) of eq. `eq:upper-half-relaxed`,
whose infimum over `δ > 0` is the upper half-relaxed limit `u^*(x)` (`upperHalfRelaxedLimit_eq_iInf_relaxedSup`);
`EReal`-valued, as in `upperHalfRelaxedLimit`. -/
noncomputable def relaxedSup (u : ℕ → Plane → ℝ) (δ : ℝ) (x : Plane) : EReal :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)

/-- The infimum `inf {u_n(y) | ‖y - x‖ + n⁻¹ ≤ δ}` (over `n ≥ 1`) of eq. `eq:lower-half-relaxed`,
whose supremum over `δ > 0` is the lower half-relaxed limit `u_*(x)` (`lowerHalfRelaxedLimit_eq_iSup_relaxedInf`);
`EReal`-valued, as in `lowerHalfRelaxedLimit`. -/
noncomputable def relaxedInf (u : ℕ → Plane → ℝ) (δ : ℝ) (x : Plane) : EReal :=
  ⨅ (n : ℕ) (_ : 1 ≤ n) (y : Plane) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)

lemma upperHalfRelaxedLimit_eq_iInf_relaxedSup (u : ℕ → Plane → ℝ) (x : Plane) :
    upperHalfRelaxedLimit u x = ⨅ δ > (0 : ℝ), relaxedSup u δ x := rfl

lemma lowerHalfRelaxedLimit_eq_iSup_relaxedInf (u : ℕ → Plane → ℝ) (x : Plane) :
    lowerHalfRelaxedLimit u x = ⨆ δ > (0 : ℝ), relaxedInf u δ x := rfl

lemma coe_le_relaxedSup {n : ℕ} (hn : 1 ≤ n) {x y : Plane} {δ : ℝ} (h : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) :
    (u n y : EReal) ≤ relaxedSup u δ x :=
  le_iSup₂_of_le n hn (le_iSup₂_of_le (f := fun y (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) => (u n y : EReal)) y h le_rfl)

lemma relaxedInf_le_coe {n : ℕ} (hn : 1 ≤ n) {x y : Plane} {δ : ℝ} (h : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) :
    relaxedInf u δ x ≤ (u n y : EReal) :=
  iInf₂_le_of_le n hn (iInf₂_le_of_le (f := fun y (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) => (u n y : EReal)) y h le_rfl)

/-- Moving the center: if `‖x' - x‖ + δ' ≤ δ`, the set defining `relaxedSup u δ' x'` is contained in the one
defining `relaxedSup u δ x`. -/
lemma relaxedSup_mono {x x' : Plane} {δ δ' : ℝ} (h : ‖x' - x‖ + δ' ≤ δ) :
    relaxedSup u δ' x' ≤ relaxedSup u δ x :=
  iSup₂_le fun n hn => iSup₂_le fun y hy => coe_le_relaxedSup hn (by
    have := norm_sub_le_norm_sub_add_norm_sub y x' x
    linarith)

/-- Moving the center: if `‖x' - x‖ + δ' ≤ δ`, then `relaxedInf u δ x ≤ relaxedInf u δ' x'`. -/
lemma relaxedInf_anti {x x' : Plane} {δ δ' : ℝ} (h : ‖x' - x‖ + δ' ≤ δ) :
    relaxedInf u δ x ≤ relaxedInf u δ' x' :=
  le_iInf₂ fun n hn => le_iInf₂ fun y hy => relaxedInf_le_coe hn (by
    have := norm_sub_le_norm_sub_add_norm_sub y x' x
    linarith)

lemma upperHalfRelaxedLimit_le_relaxedSup {x : Plane} {δ : ℝ} (hδ : 0 < δ) :
    upperHalfRelaxedLimit u x ≤ relaxedSup u δ x :=
  iInf₂_le (f := fun δ (_ : δ > 0) => relaxedSup u δ x) δ hδ

lemma relaxedInf_le_lowerHalfRelaxedLimit {x : Plane} {δ : ℝ} (hδ : 0 < δ) :
    relaxedInf u δ x ≤ lowerHalfRelaxedLimit u x :=
  le_iSup₂ (f := fun δ (_ : δ > 0) => relaxedInf u δ x) δ hδ

lemma exists_relaxedSup_lt {x : Plane} {c : EReal} (h : upperHalfRelaxedLimit u x < c) :
    ∃ δ > 0, relaxedSup u δ x < c := by
  rw [upperHalfRelaxedLimit_eq_iInf_relaxedSup] at h
  simpa only [iInf_lt_iff, exists_prop] using h

lemma exists_lt_relaxedInf {x : Plane} {c : EReal} (h : c < lowerHalfRelaxedLimit u x) :
    ∃ δ > 0, c < relaxedInf u δ x := by
  rw [lowerHalfRelaxedLimit_eq_iSup_relaxedInf] at h
  simpa only [lt_iSup_iff, exists_prop] using h

/-- `n⁻¹ ≤ (N + 1)⁻¹` with `n ≥ 1` forces `n ≥ N + 1`. -/
lemma succ_le_of_inv_le {n N : ℕ} (hn : 1 ≤ n) (h : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹) : N + 1 ≤ n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := (inv_le_inv₀ hpos (by positivity)).1 h
  exact_mod_cast this

/-- For every `δ > 0`, eventually `n ≥ 1` and `n⁻¹ ≤ δ`. -/
lemma eventually_one_le_and_inv_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n : ℝ)⁻¹ ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  refine ⟨le_trans (Nat.le_add_left 1 N) hn, ?_⟩
  have h : ((N : ℝ) + 1) ≤ n := by exact_mod_cast hn
  calc (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) h
    _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
    _ ≤ δ := hN.le

/-! ## Semicontinuity -/

/-- The upper half-relaxed limit `u^*` (eq. `eq:upper-half-relaxed`) is upper semicontinuous on `ℝ²`
(paper, proof of Theorem 1.1; Bardi-Capuzzo-Dolcetta, Chapter 5). -/
theorem upperSemicontinuous_upperHalfRelaxedLimit (u : ℕ → Plane → ℝ) :
    UpperSemicontinuous (upperHalfRelaxedLimit u) := by
  intro x c hc
  obtain ⟨δ, hδ, hlt⟩ := exists_relaxedSup_lt hc
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with x' hx'
  rw [mem_ball, dist_eq_norm] at hx'
  exact ((upperHalfRelaxedLimit_le_relaxedSup (half_pos hδ)).trans
    (relaxedSup_mono (by linarith))).trans_lt hlt

/-- The lower half-relaxed limit `u_*` (eq. `eq:lower-half-relaxed`) is lower semicontinuous on `ℝ²`
(paper, proof of Theorem 1.1; Bardi-Capuzzo-Dolcetta, Chapter 5). -/
theorem lowerSemicontinuous_lowerHalfRelaxedLimit (u : ℕ → Plane → ℝ) :
    LowerSemicontinuous (lowerHalfRelaxedLimit u) := by
  intro x c hc
  obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf hc
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with x' hx'
  rw [mem_ball, dist_eq_norm] at hx'
  exact hlt.trans_le ((relaxedInf_anti (by linarith)).trans
    (relaxedInf_le_lowerHalfRelaxedLimit (half_pos hδ)))

/-! ## Bounds -/

/-- If `limsup_{n → ∞} sup_{ℝ²} u_n ≤ c` (the conclusion of Lemma 4.2), then `u^* ≤ c` on `ℝ²`. -/
theorem upperHalfRelaxedLimit_le_of_limsup_le {c : EReal}
    (h : limsup (fun n : ℕ => ⨆ y : Plane, (u n y : EReal)) atTop ≤ c) (x : Plane) :
    upperHalfRelaxedLimit u x ≤ c := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt (h.trans_lt hz))
  refine (upperHalfRelaxedLimit_le_relaxedSup (δ := ((N : ℝ) + 1)⁻¹) (by positivity)).trans
    (iSup₂_le fun n hn => iSup₂_le fun y hy => ?_)
  have hnN : N ≤ n :=
    le_trans (Nat.le_succ N) (succ_le_of_inv_le hn (by have := norm_nonneg (y - x); linarith))
  exact (le_iSup (fun y => (u n y : EReal)) y).trans (hN n hnN).le

/-- If `u_n ≥ a` on `ℝ²` for all `n ≥ 1`, then `u_* ≥ a` on `ℝ²`. -/
theorem le_lowerHalfRelaxedLimit_of_le {a : EReal} (h : ∀ n : ℕ, 1 ≤ n → ∀ y : Plane, a ≤ (u n y : EReal))
    (x : Plane) : a ≤ lowerHalfRelaxedLimit u x :=
  (show a ≤ relaxedInf u 1 x from le_iInf₂ fun n hn => le_iInf₂ fun y _ => h n hn y).trans
    (relaxedInf_le_lowerHalfRelaxedLimit one_pos)

/-! ## Equal half-relaxed limits and uniform convergence -/

/-- **Uniform lower bound on a compact set** (eq. `eq:lower-half-relaxed`): if
`c < u_*` on a compact `K`, then for all large `n`, `c < u_n` on `K`. -/
lemma eventually_forall_lt_of_lt_lowerHalfRelaxedLimit {u : ℕ → Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    {c : ℝ} (h : ∀ z ∈ K, (c : EReal) < lowerHalfRelaxedLimit u z) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, c < u n y := by
  have hs : ∀ y ∈ K, {p : ℕ × Plane | c < u p.1 p.2} ∈ (atTop : Filter ℕ) ×ˢ nhds y := by
    intro y hy
    obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf (h y hy)
    refine Filter.mem_of_superset (Filter.prod_mem_prod (eventually_one_le_and_inv_le (half_pos hδ))
      (Metric.ball_mem_nhds y (half_pos hδ))) ?_
    rintro ⟨n, z⟩ ⟨⟨hn, hinv⟩, hz⟩
    have hz' : ‖z - y‖ < δ / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have := hlt.trans_le (relaxedInf_le_coe hn (by linarith : ‖z - y‖ + (n : ℝ)⁻¹ ≤ δ))
    exact EReal.coe_lt_coe_iff.1 this
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall hs)
  filter_upwards [ht₁] with n hn y hy
  exact hsub (show (n, y) ∈ t₁ ×ˢ t₂ from ⟨hn, subset_of_mem_nhdsSet ht₂ hy⟩)


/-- Local form of the "if" direction: if `u^*(x) = u_*(x) = a ∈ ℝ`, then for every `ε > 0` there is `δ > 0` such
that, for `‖y - x‖ ≤ δ`, `u^*(y) < a + ε`, `a - ε < u_*(y)`, and `|u_n(y) - a| < ε` whenever `n ≥ 1` and `n⁻¹ ≤ δ`. -/
lemma exists_forall_halfRelaxedLimit_near {x : Plane} {a : ℝ} (hup : upperHalfRelaxedLimit u x = a)
    (hlow : lowerHalfRelaxedLimit u x = a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Plane, ‖y - x‖ ≤ δ →
      upperHalfRelaxedLimit u y < ((a + ε : ℝ) : EReal) ∧ ((a - ε : ℝ) : EReal) < lowerHalfRelaxedLimit u y ∧
        ∀ n : ℕ, 1 ≤ n → (n : ℝ)⁻¹ ≤ δ → |u n y - a| < ε := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_relaxedSup_lt (c := ((a + ε : ℝ) : EReal))
    (by rw [hup]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_lt_relaxedInf (c := ((a - ε : ℝ) : EReal))
    (by rw [hlow]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  have hm := half_pos (lt_min hδ₁ hδ₂)
  have hm₁ := min_le_left δ₁ δ₂
  have hm₂ := min_le_right δ₁ δ₂
  refine ⟨min δ₁ δ₂ / 2, hm, fun y hy => ⟨?_, ?_, fun n hn hnδ => ?_⟩⟩
  · exact ((upperHalfRelaxedLimit_le_relaxedSup hm).trans (relaxedSup_mono (by linarith))).trans_lt h₁
  · exact h₂.trans_le ((relaxedInf_anti (by linarith)).trans (relaxedInf_le_lowerHalfRelaxedLimit hm))
  · have hle := (coe_le_relaxedSup (u := u) hn (x := x) (δ := δ₁) (by linarith)).trans_lt h₁
    have hge := h₂.trans_le (relaxedInf_le_coe (u := u) hn (x := x) (y := y) (δ := δ₂) (by linarith))
    rw [EReal.coe_lt_coe_iff] at hle hge
    rw [abs_sub_lt_iff]
    constructor <;> linarith

/-- If the half-relaxed limits agree and are real on `K`, `u^* = u_* = g` there, then `g` is continuous on `K`
(paper, proof of Theorem 1.1: the common value is the continuous function `ū`). -/
theorem continuousOn_of_halfRelaxedLimit_eq {K : Set Plane} {g : Plane → ℝ}
    (hup : ∀ x ∈ K, upperHalfRelaxedLimit u x = g x) (hlow : ∀ x ∈ K, lowerHalfRelaxedLimit u x = g x) :
    ContinuousOn g K := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hloc⟩ := exists_forall_halfRelaxedLimit_near (hup x hx) (hlow x hx) hε
  refine ⟨δ, hδ, fun {y} hy hyx => ?_⟩
  obtain ⟨h1, h2, -⟩ := hloc y (by rw [← dist_eq_norm]; exact hyx.le)
  rw [hup y hy, EReal.coe_lt_coe_iff] at h1
  rw [hlow y hy, EReal.coe_lt_coe_iff] at h2
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- **Equal half-relaxed limits give uniform convergence** (paper, proof of Theorem 1.1, "if"): if
`u^* = u_* = g` with `g` real-valued on a compact set `K`, then `u_n → g` uniformly on `K`. -/
theorem tendstoUniformlyOn_of_halfRelaxedLimit_eq {K : Set Plane} (hK : IsCompact K) {g : Plane → ℝ}
    (hup : ∀ x ∈ K, upperHalfRelaxedLimit u x = g x) (hlow : ∀ x ∈ K, lowerHalfRelaxedLimit u x = g x) :
    TendstoUniformlyOn u g atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨δ, hδ, hloc⟩ := exists_forall_halfRelaxedLimit_near (hup x hx) (hlow x hx) (half_pos hε)
  refine ⟨K ∩ closedBall x δ, inter_mem_nhdsWithin K (closedBall_mem_nhds x hδ), ?_⟩
  filter_upwards [eventually_one_le_and_inv_le hδ] with n hn y hy
  obtain ⟨h1, h2, h3⟩ := hloc y (by rw [← dist_eq_norm]; exact hy.2)
  have h4 := h3 n hn.1 hn.2
  rw [hup y hy.1, EReal.coe_lt_coe_iff] at h1
  rw [hlow y hy.1, EReal.coe_lt_coe_iff] at h2
  rw [abs_sub_lt_iff] at h4
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Local form of the "only if" direction: if `u_n → g` uniformly on a neighborhood `V` of `x` and `g` is continuous
at `x`, then for every `ε > 0` there is `δ > 0` with `|u_n(y) - g(x)| < ε` whenever `n ≥ 1` and
`‖y - x‖ + n⁻¹ ≤ δ`. -/
lemma exists_forall_abs_sub_lt_of_tendstoUniformlyOn {V : Set Plane} {g : Plane → ℝ} {x : Plane}
    (hV : V ∈ 𝓝 x) (hu : TendstoUniformlyOn u g atTop V) (hg : ContinuousAt g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, 1 ≤ n → ∀ y : Plane, ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ → |u n y - g x| < ε := by
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ y in 𝓝 x, y ∈ V from hV).and (Metric.tendsto_nhds.1 hg (ε / 2) (half_pos hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε))
  have hN₁ : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := by positivity
  refine ⟨min r ((N : ℝ) + 1)⁻¹, lt_min hr hN₁, fun n hn y hy => ?_⟩
  have hn₀ : (0 : ℝ) < (n : ℝ)⁻¹ := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hmr := min_le_left r ((N : ℝ) + 1)⁻¹
  have hmN := min_le_right r ((N : ℝ) + 1)⁻¹
  have hnN : N ≤ n :=
    le_trans (Nat.le_succ N) (succ_le_of_inv_le hn (by have := norm_nonneg (y - x); linarith))
  obtain ⟨hyV, hgy⟩ := hrV (show dist y x < r by rw [dist_eq_norm]; linarith)
  have huy := hN n hnN y hyV
  rw [Real.dist_eq] at hgy huy
  calc |u n y - g x| = |(u n y - g y) + (g y - g x)| := by ring_nf
    _ ≤ |u n y - g y| + |g y - g x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by rw [abs_sub_comm (u n y)]; exact add_lt_add huy hgy
    _ = ε := add_halves ε

/-- **Uniform convergence gives the half-relaxed limits** (paper, proof of Theorem 1.1, "only if"): if
`u_n → g` uniformly on a neighborhood `V` of `x` and `g` is continuous at `x`, then `u^*(x) = g(x)`. -/
theorem upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn {V : Set Plane} {g : Plane → ℝ} {x : Plane}
    (hV : V ∈ 𝓝 x) (hu : TendstoUniformlyOn u g atTop V) (hg : ContinuousAt g x) :
    upperHalfRelaxedLimit u x = g x := by
  have hupper : upperHalfRelaxedLimit u x ≤ g x := by
    rw [← EReal.le_of_forall_lt_iff_le]
    intro z hz
    rw [EReal.coe_lt_coe_iff] at hz
    obtain ⟨δ, hδ, hloc⟩ := exists_forall_abs_sub_lt_of_tendstoUniformlyOn hV hu hg (sub_pos.2 hz)
    refine (upperHalfRelaxedLimit_le_relaxedSup hδ).trans (iSup₂_le fun n hn => iSup₂_le fun y hy => ?_)
    have := abs_sub_lt_iff.1 (hloc n hn y hy)
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hlower : (g x : EReal) ≤ lowerHalfRelaxedLimit u x := by
    rw [← EReal.ge_of_forall_gt_iff_ge]
    intro z hz
    rw [EReal.coe_lt_coe_iff] at hz
    obtain ⟨δ, hδ, hloc⟩ := exists_forall_abs_sub_lt_of_tendstoUniformlyOn hV hu hg (sub_pos.2 hz)
    refine le_trans (show (z : EReal) ≤ relaxedInf u δ x from le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_)
      (relaxedInf_le_lowerHalfRelaxedLimit hδ)
    have := abs_sub_lt_iff.1 (hloc n hn y hy)
    exact EReal.coe_le_coe_iff.2 (by linarith)
  exact le_antisymm hupper (hlower.trans (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x))

/-- **Uniform convergence gives the half-relaxed limits** (paper, proof of Theorem 1.1, "only if"): if
`u_n → g` uniformly on a neighborhood `V` of `x` and `g` is continuous at `x`, then `u_*(x) = g(x)`. -/
theorem lowerHalfRelaxedLimit_eq_of_tendstoUniformlyOn {V : Set Plane} {g : Plane → ℝ} {x : Plane}
    (hV : V ∈ 𝓝 x) (hu : TendstoUniformlyOn u g atTop V) (hg : ContinuousAt g x) :
    lowerHalfRelaxedLimit u x = g x := by
  have hlower : (g x : EReal) ≤ lowerHalfRelaxedLimit u x := by
    rw [← EReal.ge_of_forall_gt_iff_ge]
    intro z hz
    rw [EReal.coe_lt_coe_iff] at hz
    obtain ⟨δ, hδ, hloc⟩ := exists_forall_abs_sub_lt_of_tendstoUniformlyOn hV hu hg (sub_pos.2 hz)
    refine le_trans (show (z : EReal) ≤ relaxedInf u δ x from le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_)
      (relaxedInf_le_lowerHalfRelaxedLimit hδ)
    have := abs_sub_lt_iff.1 (hloc n hn y hy)
    exact EReal.coe_le_coe_iff.2 (by linarith)
  refine le_antisymm ?_ hlower
  rw [← upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn hV hu hg]
  exact lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x

end ParetoPeeling
