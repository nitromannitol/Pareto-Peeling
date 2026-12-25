import ParetoPeeling.Steps.Corrected.GeneralCorollariesEfficient
import ParetoPeeling.Proofs.Sec4.Lemma43Printed

/-! # Compatibility and density bounds for mass coordinates -/

open Set MeasureTheory

namespace ParetoPeeling

open Lemma23Counterexample (ellOne)

/-- The domain of Theorem B is compatible with the ℓ¹ norm. -/
theorem massCoordinates_preimage_compatible (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hαpos : ∀ t, 0 < α t)
    (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    (D : Set Plane) (hopen : IsOpen D) (hbounded : Bornology.IsBounded D) (hconv : Convex ℝ D) :
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume)
    IsCompatible ellOne (T ⁻¹' D) := by
  obtain ⟨ho, hb⟩ := massCoordinates_preimage_open_bounded α β hα hβ hαpos hβpos
    hαsurj hβsurj D hopen hbounded
  have he := massCoordinates_preimage_efficient α β hα hβ hαpos hβpos
    hαsurj hβsurj D hopen hbounded hconv
  exact prop45 thm21 ellOne _ Lemma43Printed.isPolyhedral_ellOne hb ho he

/-- A positive continuous product density has positive lower and finite upper
bounds on the closure of every bounded planar set. -/
theorem productDensity_bounds (α β : ℝ → ℝ) (c : ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hαpos : ∀ t, 0 < α t)
    (hβpos : ∀ t, 0 < β t) (hc : 0 < c) (U : Set Plane) (hU : Bornology.IsBounded U) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x ∈ closure U, m ≤ c * α (x 0) * β (x 1) ∧
      c * α (x 0) * β (x 1) ≤ M := by
  let f : Plane → ℝ := fun x => c * α (x 0) * β (x 1)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  by_cases hne : (closure U).Nonempty
  · obtain ⟨a, ha, hmin⟩ := hU.isCompact_closure.exists_isMinOn hne hf.continuousOn
    obtain ⟨b, hb, hmax⟩ := hU.isCompact_closure.exists_isMaxOn hne hf.continuousOn
    refine ⟨f a, f b, mul_pos (mul_pos hc (hαpos _)) (hβpos _), ?_⟩
    intro x hx
    exact ⟨hmin hx, hmax hx⟩
  · refine ⟨1, 1, by norm_num, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

/-- The product density is admissible on any bounded planar domain. -/
theorem productDensity_admissible (α β : ℝ → ℝ) (c : ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hαpos : ∀ t, 0 < α t)
    (hβpos : ∀ t, 0 < β t) (hc : 0 < c) (U : Set Plane) (hU : Bornology.IsBounded U) :
    IsAdmissibleDensity U (fun x => c * α (x 0) * β (x 1)) := by
  obtain ⟨m, M, hm, hbound⟩ := productDensity_bounds α β c hα hβ hαpos hβpos hc U hU
  refine ⟨⟨M, fun x hx => (hbound x (subset_closure hx)).2⟩,
    fun x hx => hm.trans_le (hbound x (subset_closure hx)).1, ?_⟩
  have hf : Continuous (fun x : Plane => c * α (x 0) * β (x 1)) := by fun_prop
  exact hf.continuousOn

end ParetoPeeling
