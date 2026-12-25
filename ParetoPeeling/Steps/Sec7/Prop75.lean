import ParetoPeeling.Steps.Sec7.Prop74

/-! # Steps of the proof of Proposition 7.5 (`prop:epsilon-choice`)

Division into steps of the printed proof of Proposition 7.5.

The printed proof splits into Case (i) `N(q) = {p}` and Case (ii) `N(q) = ∅`. The argument of Case (ii)
 never uses `N(q) = ∅`: it only uses that `q ∈ ℰ̃`, that `q'^⊥ ∈ 𝒬_{p'}` for `p' ∈ N(q')`, the
finiteness of `𝒩*(δ)` (eq. `eq:finite-set`) and the closedness of each `𝒬_p`. The formal proof
therefore runs the Case (ii) argument for every `q ∈ ℰ̃`, with the sequential compactness argument replaced by an
equivalent finite one:

* `Prop75UpperHalfStep`: for `q'` close to `q` and `p' ∈ N(q')`,
  `𝒬_{p'} ⊆ {⟨·, q^⊥⟩ ≥ 0}` (the segment from `v ∈ 𝒬_{p'}` with `⟨v, q^⊥⟩ < 0` to `q'^⊥` would cross `ℝ q`);
* `Prop75WideStep`: for `q'` close to `q`, `p' ∈ N(q')` and a nonzero `v ∈ 𝒬_{p'}` in
  `Ā_{ζ₀}(q)`, the unit vectors `v / |v|` and `q'^⊥ / |q'^⊥|` of `𝒬_{p'}` have `|cross| > 1/4`, i.e.
  `p' ∈ 𝒩*(1/4)` (`PlanarNorm.wideCornerSet`, which normalizes `v, w` to unit length);
* `Prop75FixedConeStep`: for a single `p ∈ 𝒩*`, `𝒬_p ∩ Ā_ζ(q) = {0}` for some `ζ > 0`,
  since `±q ∉ 𝒬_p` (`q ∈ ℰ̃`) and `𝒬_p` is closed;
* `Prop25WideFiniteStep` (proved as `prop25WideFiniteStep`): `𝒩*(1/4)` is finite.

`ζ(q)` is then any positive number below `ζ₀` and below the finitely many constants of `Prop75FixedConeStep` for
`p ∈ 𝒩*(1/4)`. Here `Ā_ζ(q)` is `closure (conicNbhd ζ q)`, computed in `closure_conicNbhd`.
-/

open scoped InnerProductSpace Pointwise Topology

namespace ParetoPeeling

/-! ### The closed double cone `Ā_ζ(q)` -/

/-- `A_ζ(q)` is increasing in `ζ`. -/
lemma conicNbhd_mono {ζ ζ' : ℝ} (h : ζ ≤ ζ') (q : Plane) : conicNbhd ζ q ⊆ conicNbhd ζ' q :=
  fun _ hv => lt_of_lt_of_le hv (mul_le_mul_of_nonneg_right h (abs_nonneg _))

/-- `Ā_ζ(q) ⊆ {v | |⟨v, q^⊥⟩| ≤ ζ |⟨v, q⟩|}`. -/
lemma closure_conicNbhd_subset (ζ : ℝ) (q : Plane) :
    closure (conicNbhd ζ q) ⊆ {v | |⟪v, perp q⟫_ℝ| ≤ ζ * |⟪v, q⟫_ℝ|} := by
  refine closure_minimal (fun v hv => (show |⟪v, perp q⟫_ℝ| ≤ ζ * |⟪v, q⟫_ℝ| from le_of_lt hv))
    (isClosed_le ?_ ?_) <;> fun_prop

/-- For `q ≠ 0` and `ζ > 0`, `{v | |⟨v, q^⊥⟩| ≤ ζ |⟨v, q⟩|} ⊆ Ā_ζ(q)`: move `v` away from the origin along
`± q`. -/
lemma subset_closure_conicNbhd {ζ : ℝ} (hζ : 0 < ζ) {q : Plane} (hq : q ≠ 0) :
    {v | |⟪v, perp q⟫_ℝ| ≤ ζ * |⟪v, q⟫_ℝ|} ⊆ closure (conicNbhd ζ q) := by
  intro v hv
  have hqq : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.mpr hq
  obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * ⟪v, q⟫_ℝ := by
    rcases le_total 0 ⟪v, q⟫_ℝ with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlim : Filter.Tendsto (fun t : ℝ => v + t • (σ • q)) (𝓝[>] 0) (𝓝 v) := by
    have : Continuous fun t : ℝ => v + t • (σ • q) := by fun_prop
    exact (this.tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have e1 : ⟪v + t • (σ • q), perp q⟫_ℝ = ⟪v, perp q⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_perp]; ring
  have e2 : ⟪v + t • (σ • q), q⟫_ℝ = ⟪v, q⟫_ℝ + t * σ * ⟪q, q⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  show |⟪v + t • (σ • q), perp q⟫_ℝ| < ζ * |⟪v + t • (σ • q), q⟫_ℝ|
  rw [e1, e2]
  have habs : |⟪v, q⟫_ℝ| + t * ⟪q, q⟫_ℝ ≤ |⟪v, q⟫_ℝ + t * σ * ⟪q, q⟫_ℝ| := by
    have h1 : |⟪v, q⟫_ℝ| = σ * ⟪v, q⟫_ℝ := by
      rcases hσ with rfl | rfl
      · rw [one_mul]; exact abs_of_nonneg (by linarith)
      · rw [neg_one_mul]; exact abs_of_nonpos (by linarith)
    calc |⟪v, q⟫_ℝ| + t * ⟪q, q⟫_ℝ = σ * (⟪v, q⟫_ℝ + t * σ * ⟪q, q⟫_ℝ) := by
          rw [h1]; linear_combination (-(t * ⟪q, q⟫_ℝ)) * hσ2
      _ ≤ |σ * (⟪v, q⟫_ℝ + t * σ * ⟪q, q⟫_ℝ)| := le_abs_self _
      _ = |⟪v, q⟫_ℝ + t * σ * ⟪q, q⟫_ℝ| := by
          rw [abs_mul]; rcases hσ with rfl | rfl <;> norm_num
  have hv' : |⟪v, perp q⟫_ℝ| ≤ ζ * |⟪v, q⟫_ℝ| := hv
  have : 0 < ζ * (t * ⟪q, q⟫_ℝ) := mul_pos hζ (mul_pos ht hqq)
  nlinarith [mul_le_mul_of_nonneg_left habs hζ.le]

/-- `Ā_ζ(q) = {v | |⟨v, q^⊥⟩| ≤ ζ |⟨v, q⟩|}` for `q ≠ 0` and `ζ > 0`. -/
theorem closure_conicNbhd {ζ : ℝ} (hζ : 0 < ζ) {q : Plane} (hq : q ≠ 0) :
    closure (conicNbhd ζ q) = {v | |⟪v, perp q⟫_ℝ| ≤ ζ * |⟪v, q⟫_ℝ|} :=
  (closure_conicNbhd_subset ζ q).antisymm (subset_closure_conicNbhd hζ hq)

/-- `0 ∈ Ā_ζ(q)` for `q ≠ 0` and `ζ > 0`. -/
lemma zero_mem_closure_conicNbhd {ζ : ℝ} (hζ : 0 < ζ) {q : Plane} (hq : q ≠ 0) :
    (0 : Plane) ∈ closure (conicNbhd ζ q) := by
  rw [closure_conicNbhd hζ hq]
  simp

/-! ### The steps of Proposition 7.5 -/

/-- **Step of Proposition 7.5** (also the last paragraph of
Case (i)): for `q ∈ ℰ̃` there is `R > 0` such that `𝒬_{p'} ⊆ {v | ⟨v, q^⊥⟩ ≥ 0}` whenever
`q' ∈ B(q, R) ∩ {φ = 1}` and `p' ∈ N(q')`. -/
def Prop75UpperHalfStep : Prop :=
  ∀ φ : PlanarNorm, ∀ q ∈ φ.offFacetExtremeSet, ∃ R : ℝ, 0 < R ∧
    ∀ q' ∈ Metric.ball q R ∩ {x | φ x = 1}, ∀ p' ∈ φ.perpCorners q',
      φ.facetCone p' ⊆ {v | 0 ≤ ⟪v, perp q⟫_ℝ}

/-- **Step of Proposition 7.5**: for `q ∈ ℰ̃` there are
`R, ζ₀ > 0` such that, if `q' ∈ B(q, R) ∩ {φ = 1}`, `p' ∈ N(q')` and `𝒬_{p'} ∩ Ā_{ζ₀}(q)` contains a nonzero
vector, then `p' ∈ 𝒩*(1/4)` (`PlanarNorm.wideCornerSet`): `𝒬_{p'}` contains `q'^⊥` and a vector close to the
line `ℝ q`, so two unit vectors of `𝒬_{p'}` have cross product larger than `1/4`. -/
def Prop75WideStep : Prop :=
  ∀ φ : PlanarNorm, ∀ q ∈ φ.offFacetExtremeSet, ∃ R : ℝ, 0 < R ∧ ∃ ζ₀ : ℝ, 0 < ζ₀ ∧
    ∀ q' ∈ Metric.ball q R ∩ {x | φ x = 1}, ∀ p' ∈ φ.perpCorners q',
      ∀ v ∈ φ.facetCone p' ∩ closure (conicNbhd ζ₀ q), v ≠ 0 → p' ∈ φ.wideCornerSet (1 / 4)

/-- **Step of Proposition 7.5**: for `q ∈ ℰ̃` and a fixed
`p ∈ 𝒩*` there is `ζ > 0` with `𝒬_p ∩ Ā_ζ(q) ⊆ {0}` (`𝒬_p` is closed and does not contain `±q`). -/
def Prop75FixedConeStep : Prop :=
  ∀ φ : PlanarNorm, ∀ q ∈ φ.offFacetExtremeSet, ∀ p ∈ φ.cornerSet,
    ∃ ζ : ℝ, 0 < ζ ∧ φ.facetCone p ∩ closure (conicNbhd ζ q) ⊆ {0}

/-- Proposition 7.5 from its steps, with the finiteness of
`𝒩*(1/4)` (eq. `eq:finite-set`). -/
theorem prop75_of_steps (hU : Prop75UpperHalfStep) (hW : Prop75WideStep) (hF : Prop75FixedConeStep)
    (hfin : Prop25WideFiniteStep) : Prop75EpsilonChoiceStmt := by
  intro φ q hq
  have hq0 := φ.ne_zero_of_mem_offFacetExtremeSet hq
  obtain ⟨R₁, hR₁, hU'⟩ := hU φ q hq
  obtain ⟨R₂, hR₂, ζ₀, hζ₀, hW'⟩ := hW φ q hq
  have hev : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ ≤ ζ₀ ∧
      ∀ p ∈ φ.wideCornerSet (1 / 4), φ.facetCone p ∩ closure (conicNbhd ζ q) ⊆ {0} := by
    refine Filter.Eventually.and ((eventually_le_nhds hζ₀).filter_mono nhdsWithin_le_nhds)
      ((Filter.eventually_all_finite (hfin φ (1 / 4) (by norm_num))).mpr fun p hp => ?_)
    obtain ⟨ζp, hζp, hp'⟩ := hF φ q hq p hp.1
    filter_upwards [(eventually_lt_nhds hζp).filter_mono nhdsWithin_le_nhds] with ζ hζ
    exact (Set.inter_subset_inter_right _ (closure_mono (conicNbhd_mono hζ.le q))).trans hp'
  obtain ⟨ζ, ⟨hζ₀', hζF⟩, hζ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hζ : 0 < ζ := hζ
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ζ, hζ, fun q' hq' p' hp' => ⟨?_, ?_⟩⟩
  · exact hU' q' ⟨Metric.ball_subset_ball (min_le_left _ _) hq'.1, hq'.2⟩ p' hp'
  · refine Set.Subset.antisymm (fun v hv => ?_) ?_
    · rw [Set.mem_singleton_iff]
      by_contra hv0
      have hw := hW' q' ⟨Metric.ball_subset_ball (min_le_right _ _) hq'.1, hq'.2⟩ p' hp' v
        ⟨hv.1, closure_mono (conicNbhd_mono hζ₀' q) hv.2⟩ hv0
      exact hv0 (hζF p' hw hv)
    · rw [Set.singleton_subset_iff]
      exact ⟨φ.zero_mem_facetCone p', zero_mem_closure_conicNbhd hζ hq0⟩

end ParetoPeeling
