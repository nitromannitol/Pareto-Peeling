import ParetoPeeling.Steps.Thm81.ComparisonSteps
import ParetoPeeling.Infra.HalfRelaxed

/-! Lower half-relaxed limits in arbitrary dimension. -/

open Filter Set Topology Metric

namespace ParetoPeeling.HigherDim

/-- The infimum over queries and indices in a relaxed neighborhood. -/
noncomputable def relaxedInf {d : ℕ} (u : ℕ → Space d → ℝ) (δ : ℝ) (x : Space d) : EReal :=
  ⨅ (n : ℕ) (_ : 1 ≤ n) (y : Space d) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)

/-- The Barles-Perthame lower half-relaxed limit. -/
noncomputable def lowerHalfRelaxedLimit {d : ℕ} (u : ℕ → Space d → ℝ) (x : Space d) : EReal :=
  ⨆ δ > (0 : ℝ), relaxedInf u δ x

variable {d : ℕ} {u : ℕ → Space d → ℝ}

lemma relaxedInf_le_coe {n : ℕ} (hn : 1 ≤ n) {x y : Space d} {δ : ℝ}
    (h : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) : relaxedInf u δ x ≤ (u n y : EReal) :=
  iInf₂_le_of_le n hn (iInf₂_le_of_le (f := fun y (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) =>
    (u n y : EReal)) y h le_rfl)

lemma relaxedInf_anti {x x' : Space d} {δ δ' : ℝ} (h : ‖x' - x‖ + δ' ≤ δ) :
    relaxedInf u δ x ≤ relaxedInf u δ' x' :=
  le_iInf₂ fun n hn => le_iInf₂ fun y hy => relaxedInf_le_coe hn (by
    have := norm_sub_le_norm_sub_add_norm_sub y x' x
    linarith)

lemma relaxedInf_le_lowerHalfRelaxedLimit {x : Space d} {δ : ℝ} (hδ : 0 < δ) :
    relaxedInf u δ x ≤ lowerHalfRelaxedLimit u x :=
  le_iSup₂ (f := fun δ (_ : δ > 0) => relaxedInf u δ x) δ hδ

lemma exists_lt_relaxedInf {x : Space d} {c : EReal} (h : c < lowerHalfRelaxedLimit u x) :
    ∃ δ > 0, c < relaxedInf u δ x := by
  simpa only [lowerHalfRelaxedLimit, lt_iSup_iff, exists_prop] using h

/-- Lower half-relaxed limits are lower semicontinuous. -/
theorem lowerSemicontinuous_lowerHalfRelaxedLimit (u : ℕ → Space d → ℝ) :
    LowerSemicontinuous (lowerHalfRelaxedLimit u) := by
  intro x c hc
  obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf hc
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with x' hx'
  rw [mem_ball, dist_eq_norm] at hx'
  exact hlt.trans_le ((relaxedInf_anti (by linarith)).trans
    (relaxedInf_le_lowerHalfRelaxedLimit (half_pos hδ)))

/-- Strict lower bounds for the lower half-relaxed limit hold eventually
uniformly on compact sets. -/
theorem eventually_forall_lt_of_lt_lowerHalfRelaxedLimit {K : Set (Space d)} (hK : IsCompact K)
    {c : ℝ} (h : ∀ z ∈ K, (c : EReal) < lowerHalfRelaxedLimit u z) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, c < u n y := by
  have hs : ∀ y ∈ K, {p : ℕ × Space d | c < u p.1 p.2} ∈ (atTop : Filter ℕ) ×ˢ nhds y := by
    intro y hy
    obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf (h y hy)
    refine Filter.mem_of_superset (Filter.prod_mem_prod
      (ParetoPeeling.eventually_one_le_and_inv_le (half_pos hδ))
      (Metric.ball_mem_nhds y (half_pos hδ))) ?_
    rintro ⟨n, z⟩ ⟨⟨hn, hinv⟩, hz⟩
    have hz' : ‖z - y‖ < δ / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have := hlt.trans_le (relaxedInf_le_coe hn (by linarith : ‖z - y‖ + (n : ℝ)⁻¹ ≤ δ))
    exact EReal.coe_lt_coe_iff.1 this
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall hs)
  filter_upwards [ht₁] with n hn y hy
  exact hsub (show (n, y) ∈ t₁ ×ˢ t₂ from ⟨hn, subset_of_mem_nhdsSet ht₂ hy⟩)

/-- A finite lower half-relaxed limit inherits the finite-witness property. -/
theorem lowerHalfRelaxedLimit_hasFiniteWitnessProperty
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hv : ∀ x, (v x : EReal) = lowerHalfRelaxedLimit u x)
    (hu : ∀ᶠ n in atTop, HasFiniteWitnessProperty (u n)) :
    HasFiniteWitnessProperty v := by
  intro F hF x hx
  obtain ⟨z, hz, hmin⟩ := F.exists_min_image v hF
  refine ⟨z, hz, ?_⟩
  by_contra h
  have hxz : v x < v z := lt_of_not_ge h
  let c : ℝ := (v x + v z) / 2
  have hcx : v x < c := by dsimp [c]; linarith
  have hcz : c < v z := by dsimp [c]; linarith
  have hFbound : ∀ᶠ n in atTop, ∀ y ∈ (F : Set (Space d)), c < u n y :=
    eventually_forall_lt_of_lt_lowerHalfRelaxedLimit F.finite_toSet.isCompact (by
      intro y hy
      rw [← hv y]
      exact EReal.coe_lt_coe_iff.mpr (hcz.trans_le (hmin y hy)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu.and hFbound)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let δ : ℝ := min r (((N : ℝ) + 1)⁻¹)
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hbound : (c : EReal) ≤ relaxedInf u δ x := by
    refine le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_
    have hinv : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
      have := min_le_right r (((N : ℝ) + 1)⁻¹)
      have := norm_nonneg (y - x)
      dsimp [δ] at hy
      linarith
    have hnN : N ≤ n := by have := ParetoPeeling.succ_le_of_inv_le hn hinv; omega
    have hyhull : y ∈ interior (paretoHull linfNorm (F : Set (Space d))) := by
      apply hrsub
      rw [Metric.mem_ball, dist_eq_norm]
      have := min_le_left r (((N : ℝ) + 1)⁻¹)
      have hinvpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
      dsimp [δ] at hy
      linarith
    obtain ⟨w, hw, hwle⟩ := (hN n hnN).1 F hF y hyhull
    exact EReal.coe_le_coe_iff.mpr (le_trans (le_of_lt ((hN n hnN).2 w hw)) hwle)
  have hlim : (c : EReal) ≤ lowerHalfRelaxedLimit u x :=
    hbound.trans (relaxedInf_le_lowerHalfRelaxedLimit hδ)
  rw [← hv x] at hlim
  exact (not_le_of_gt hcx) (EReal.coe_le_coe_iff.mp hlim)

end ParetoPeeling.HigherDim
