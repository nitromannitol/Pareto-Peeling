import ParetoPeeling.Steps.Corrected.BLocalViscosity

/-! # Local factors for Theorem B: transfer lemmas

Viscosity solutions in `U` only see the data in the open set `U`; the primitives of the original
factors agree with the extended ones on the closed coordinate box. -/

open Set MeasureTheory Filter

namespace ParetoPeeling

section viscosity

variable {U : Set Plane} {H f f' : Plane → ℝ} {w w' : Plane → ℝ}

theorem touchesFromAbove_congr (hU : IsOpen U) {x : Plane} (hx : x ∈ U) {ψ : Plane → ℝ}
    (hw : ∀ y ∈ U, w y = w' y) (h : TouchesFromAbove ψ w' x) : TouchesFromAbove ψ w x := by
  obtain ⟨r, hr, hle, heq⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨min r (δ / 2), lt_min hr (by positivity), fun y hy => ?_, ?_⟩
  · have hy1 : y ∈ Metric.closedBall x r := Metric.closedBall_subset_closedBall (min_le_left _ _) hy
    have hy2 : y ∈ U := hball (by
      rw [Metric.mem_ball]
      have := (Metric.mem_closedBall.1 hy).trans (min_le_right _ _)
      linarith)
    rw [hw y hy2]; exact hle y hy1
  · rw [hw x hx]; exact heq

theorem touchesFromBelow_congr (hU : IsOpen U) {x : Plane} (hx : x ∈ U) {ψ : Plane → ℝ}
    (hw : ∀ y ∈ U, w y = w' y) (h : TouchesFromBelow ψ w' x) : TouchesFromBelow ψ w x := by
  obtain ⟨r, hr, hle, heq⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨min r (δ / 2), lt_min hr (by positivity), fun y hy => ?_, ?_⟩
  · have hy1 : y ∈ Metric.closedBall x r := Metric.closedBall_subset_closedBall (min_le_left _ _) hy
    have hy2 : y ∈ U := hball (by
      rw [Metric.mem_ball]
      have := (Metric.mem_closedBall.1 hy).trans (min_le_right _ _)
      linarith)
    rw [hw y hy2]; exact hle y hy1
  · rw [hw x hx]; exact heq

/-- A viscosity solution in an open set `U` only depends on the density and the function on `U`. -/
theorem IsViscositySolution.congr_on (hU : IsOpen U) (hf : ∀ x ∈ U, f x = f' x)
    (hw : ∀ x ∈ U, w x = w' x) (h : IsViscositySolution H f U w) :
    IsViscositySolution H f' U w' := by
  have hcont : ContinuousOn w' U := h.1.congr (fun x hx => (hw x hx).symm)
  refine ⟨hcont, ⟨hcont.upperSemicontinuousOn, ?_⟩, ⟨hcont.lowerSemicontinuousOn, ?_⟩⟩
  · intro x hx ψ hψ ht
    rw [← hf x hx]
    exact h.2.1.2 x hx ψ hψ (touchesFromAbove_congr hU hx hw ht)
  · intro x hx ψ hψ ht
    rw [← hf x hx]
    exact h.2.2.2 x hx ψ hψ (touchesFromBelow_congr hU hx hw ht)

/-- The Dirichlet problem: the data are used on `U` (density) and on `closure U` (function). -/
theorem IsViscositySolutionDirichlet.congr_on (hU : IsOpen U) (hf : ∀ x ∈ U, f x = f' x)
    (hw : ∀ x ∈ closure U, w x = w' x) (h : IsViscositySolutionDirichlet H f U w) :
    IsViscositySolutionDirichlet H f' U w' := by
  refine ⟨h.1.congr (fun x hx => (hw x hx).symm),
    IsViscositySolution.congr_on hU hf (fun x hx => hw x (subset_closure hx)) h.2.1,
    fun x hx => ?_⟩
  rw [← hw x (frontier_subset_closure hx)]
  exact h.2.2 x hx

end viscosity

/-- On the closed coordinate interval the primitive of the original factor is the primitive of the
extended factor. -/
theorem LocalFactor.intervalIntegral_eq_localPrim {α : ℝ → ℝ} {a b s : ℝ}
    (hF : LocalFactor α a b s) {x : ℝ} (hx : x ∈ Icc a b) :
    intervalIntegral α s x volume = localPrim α a b s x := by
  unfold localPrim
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_notMem_pair a b] with r hr hrI
  have hs : s ∈ Icc a b := Ioo_subset_Icc_self hF.mem
  have hI : r ∈ Icc a b := Set.uIcc_subset_Icc hs hx (Set.uIoc_subset_uIcc hrI)
  have hra : r ≠ a := fun e => hr (Or.inl e)
  have hrb : r ≠ b := fun e => hr (Or.inr e)
  rw [localExt_of_mem ⟨lt_of_le_of_ne hI.1 (Ne.symm hra), lt_of_le_of_ne hI.2 hrb⟩]

/-- The closed coordinate box contains the closure of any set inside the open box. -/
theorem closure_subset_closedBox {a₁ a₂ b₁ b₂ : ℝ} {U : Set Plane}
    (hbox : ∀ x ∈ U, x 0 ∈ Ioo a₁ a₂ ∧ x 1 ∈ Ioo b₁ b₂) :
    ∀ x ∈ closure U, x 0 ∈ Icc a₁ a₂ ∧ x 1 ∈ Icc b₁ b₂ := by
  have hclosed : IsClosed {x : Plane | x 0 ∈ Icc a₁ a₂ ∧ x 1 ∈ Icc b₁ b₂} := by
    have h0 : Continuous fun x : Plane => x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have h1 : Continuous fun x : Plane => x 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  intro x hx
  have hsub : U ⊆ {x : Plane | x 0 ∈ Icc a₁ a₂ ∧ x 1 ∈ Icc b₁ b₂} := fun y hy =>
    ⟨Ioo_subset_Icc_self (hbox y hy).1, Ioo_subset_Icc_self (hbox y hy).2⟩
  exact closure_minimal hsub hclosed hx

/-- A set inside a bounded open coordinate box is bounded. -/
theorem isBounded_of_box {a₁ a₂ b₁ b₂ : ℝ} {U : Set Plane}
    (hbox : ∀ x ∈ U, x 0 ∈ Ioo a₁ a₂ ∧ x 1 ∈ Ioo b₁ b₂) : Bornology.IsBounded U := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Plane)]
  refine ⟨(|a₁| + |a₂|) + (|b₁| + |b₂|), fun x hx => ?_⟩
  obtain ⟨h0, h1⟩ := hbox x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have e0 : |x 0| ≤ |a₁| + |a₂| := by
    rw [abs_le]; constructor <;> nlinarith [h0.1, h0.2, neg_abs_le a₁, le_abs_self a₁,
      neg_abs_le a₂, le_abs_self a₂, abs_nonneg a₁, abs_nonneg a₂]
  have e1 : |x 1| ≤ |b₁| + |b₂| := by
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, neg_abs_le b₁, le_abs_self b₁,
      neg_abs_le b₂, le_abs_self b₂, abs_nonneg b₁, abs_nonneg b₂]
  have hsq := norm_sq_eq_coord x
  have hR : 0 ≤ (|a₁| + |a₂|) + (|b₁| + |b₂|) := by positivity
  by_contra hcon
  replace hcon := not_le.1 hcon
  have hx0 : x 0 ^ 2 ≤ (|a₁| + |a₂|) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (x 0), neg_abs_le (x 0)]) (le_trans (le_abs_self _) e0)
  have hx1 : x 1 ^ 2 ≤ (|b₁| + |b₂|) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (x 1), neg_abs_le (x 1)]) (le_trans (le_abs_self _) e1)
  nlinarith [norm_nonneg x, abs_nonneg a₁, abs_nonneg a₂, abs_nonneg b₁, abs_nonneg b₂]

end ParetoPeeling
