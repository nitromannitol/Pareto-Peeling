import ParetoPeeling.Statements.Thm11General

/-! # Increasing mass coordinates for product densities -/

open Set MeasureTheory

namespace ParetoPeeling

/-- The primitive of a continuous positive density is strictly increasing. -/
theorem massPrimitive_strictMono {α : ℝ → ℝ} (hα : Continuous α)
    (hpos : ∀ t, 0 < α t) :
    StrictMono (fun t => intervalIntegral α 0 t volume) := by
  intro a b hab
  have hpositive : 0 < intervalIntegral α a b volume :=
    intervalIntegral.integral_pos hab hα.continuousOn
      (fun x _ => le_of_lt (hpos x)) ⟨a, ⟨le_rfl, le_of_lt hab⟩, hpos a⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hα.intervalIntegrable (μ := volume) 0 a) (hα.intervalIntegrable (μ := volume) a b)
  linarith

/-- A positive continuous density with a surjective primitive gives an
order-preserving homeomorphism of the real line. -/
noncomputable def massPrimitiveHomeomorph (α : ℝ → ℝ) (hα : Continuous α)
    (hpos : ∀ t, 0 < α t)
    (hsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume)) : ℝ ≃ₜ ℝ :=
  ((massPrimitive_strictMono hα hpos).orderIsoOfSurjective _ hsurj).toHomeomorph

@[simp] theorem massPrimitiveHomeomorph_apply (α : ℝ → ℝ) (hα : Continuous α)
    (hpos : ∀ t, 0 < α t)
    (hsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume)) (x : ℝ) :
    massPrimitiveHomeomorph α hα hpos hsurj x = intervalIntegral α 0 x volume := rfl

/-- Increasing homeomorphisms in the two coordinates induce a homeomorphism
of the plane. -/
noncomputable def coordinateHomeomorph (A B : ℝ ≃ₜ ℝ) : Plane ≃ₜ Plane where
  toFun x := pt (A (x 0)) (B (x 1))
  invFun x := pt (A.symm (x 0)) (B.symm (x 1))
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp
    · exact A.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    · exact B.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp
    · exact A.symm.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    · exact B.symm.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous

/-- A bounded open mass-coordinate domain has a bounded open preimage. -/
theorem coordinateHomeomorph_preimage_open_bounded (A B : ℝ ≃ₜ ℝ)
    (D : Set Plane) (hopen : IsOpen D) (hbounded : Bornology.IsBounded D) :
    IsOpen ((coordinateHomeomorph A B) ⁻¹' D) ∧
      Bornology.IsBounded ((coordinateHomeomorph A B) ⁻¹' D) := by
  let T := coordinateHomeomorph A B
  refine ⟨hopen.preimage T.continuous, ?_⟩
  apply ((hbounded.isCompact_closure.image T.symm.continuous).isBounded).subset
  intro x hx
  exact ⟨T x, subset_closure hx, T.symm_apply_apply x⟩

/-- The domain in Theorem B is bounded and open. -/
theorem massCoordinates_preimage_open_bounded (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hαpos : ∀ t, 0 < α t)
    (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    (D : Set Plane) (hopen : IsOpen D) (hbounded : Bornology.IsBounded D) :
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume)
    IsOpen (T ⁻¹' D) ∧ Bornology.IsBounded (T ⁻¹' D) := by
  exact coordinateHomeomorph_preimage_open_bounded
    (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj) D hopen hbounded

end ParetoPeeling
