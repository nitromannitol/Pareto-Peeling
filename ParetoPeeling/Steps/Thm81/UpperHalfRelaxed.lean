import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed

/-! Upper half-relaxed limits and uniform convergence in arbitrary dimension. -/

open Filter Set Topology Metric

namespace ParetoPeeling.HigherDim

/-- The supremum over queries and indices in a relaxed neighborhood. -/
noncomputable def relaxedSup {d : ℕ} (u : ℕ → Space d → ℝ) (δ : ℝ) (x : Space d) : EReal :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (y : Space d) (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ), (u n y : EReal)

/-- The Barles-Perthame upper half-relaxed limit. -/
noncomputable def upperHalfRelaxedLimit {d : ℕ} (u : ℕ → Space d → ℝ) (x : Space d) : EReal :=
  ⨅ δ > (0 : ℝ), relaxedSup u δ x

variable {d : ℕ} {u : ℕ → Space d → ℝ}

lemma coe_le_relaxedSup {n : ℕ} (hn : 1 ≤ n) {x y : Space d} {δ : ℝ}
    (h : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) : (u n y : EReal) ≤ relaxedSup u δ x :=
  le_iSup₂_of_le n hn (le_iSup₂_of_le (f := fun y (_ : ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ) =>
    (u n y : EReal)) y h le_rfl)

lemma relaxedSup_mono {x x' : Space d} {δ δ' : ℝ} (h : ‖x' - x‖ + δ' ≤ δ) :
    relaxedSup u δ' x' ≤ relaxedSup u δ x :=
  iSup₂_le fun n hn => iSup₂_le fun y hy => coe_le_relaxedSup hn (by
    have := norm_sub_le_norm_sub_add_norm_sub y x' x
    linarith)

lemma upperHalfRelaxedLimit_le_relaxedSup {x : Space d} {δ : ℝ} (hδ : 0 < δ) :
    upperHalfRelaxedLimit u x ≤ relaxedSup u δ x :=
  iInf₂_le (f := fun δ (_ : δ > 0) => relaxedSup u δ x) δ hδ

lemma exists_relaxedSup_lt {x : Space d} {c : EReal} (h : upperHalfRelaxedLimit u x < c) :
    ∃ δ > 0, relaxedSup u δ x < c := by
  simpa only [upperHalfRelaxedLimit, iInf_lt_iff, exists_prop] using h

/-- Upper half-relaxed limits are upper semicontinuous. -/
theorem upperSemicontinuous_upperHalfRelaxedLimit (u : ℕ → Space d → ℝ) :
    UpperSemicontinuous (upperHalfRelaxedLimit u) := by
  intro x c hc
  obtain ⟨δ, hδ, hlt⟩ := exists_relaxedSup_lt hc
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with x' hx'
  rw [mem_ball, dist_eq_norm] at hx'
  exact ((upperHalfRelaxedLimit_le_relaxedSup (half_pos hδ)).trans
    (relaxedSup_mono (by linarith))).trans_lt hlt

/-- The lower half-relaxed limit does not exceed the upper one. -/
theorem lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit (u : ℕ → Space d → ℝ) (x : Space d) :
    lowerHalfRelaxedLimit u x ≤ upperHalfRelaxedLimit u x := by
  refine iSup₂_le fun δ₁ hδ₁ => le_iInf₂ fun δ₂ hδ₂ => ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ₁ hδ₂)
  have hN1 : 1 ≤ N + 1 := Nat.le_add_left 1 N
  have hle : ‖x - x‖ + ((N + 1 : ℕ) : ℝ)⁻¹ ≤ min δ₁ δ₂ := by
    rw [sub_self, norm_zero, zero_add, ← one_div]; push_cast; exact hN.le
  exact (relaxedInf_le_coe hN1 (hle.trans (min_le_left _ _))).trans
    (coe_le_relaxedSup hN1 (hle.trans (min_le_right _ _)))

/-- Agreement of real half-relaxed limits gives a local uniform estimate. -/
lemma exists_forall_halfRelaxedLimit_near {x : Space d} {a : ℝ}
    (hup : upperHalfRelaxedLimit u x = a) (hlow : lowerHalfRelaxedLimit u x = a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Space d, ‖y - x‖ ≤ δ →
      upperHalfRelaxedLimit u y < ((a + ε : ℝ) : EReal) ∧
      ((a - ε : ℝ) : EReal) < lowerHalfRelaxedLimit u y ∧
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

/-- Equal real half-relaxed limits yield uniform convergence on compact sets. -/
theorem tendstoUniformlyOn_of_halfRelaxedLimit_eq {K : Set (Space d)} (hK : IsCompact K)
    {g : Space d → ℝ} (hup : ∀ x ∈ K, upperHalfRelaxedLimit u x = g x)
    (hlow : ∀ x ∈ K, lowerHalfRelaxedLimit u x = g x) :
    TendstoUniformlyOn u g atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨δ, hδ, hloc⟩ := exists_forall_halfRelaxedLimit_near (hup x hx) (hlow x hx) (half_pos hε)
  refine ⟨K ∩ closedBall x δ, inter_mem_nhdsWithin K (closedBall_mem_nhds x hδ), ?_⟩
  filter_upwards [ParetoPeeling.eventually_one_le_and_inv_le hδ] with n hn y hy
  obtain ⟨h1, h2, h3⟩ := hloc y (by rw [← dist_eq_norm]; exact hy.2)
  have h4 := h3 n hn.1 hn.2
  rw [hup y hy.1, EReal.coe_lt_coe_iff] at h1
  rw [hlow y hy.1, EReal.coe_lt_coe_iff] at h2
  rw [abs_sub_lt_iff] at h4
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end ParetoPeeling.HigherDim
