import ParetoPeeling.Steps.Corrected.GeneralCorollariesHull
import ParetoPeeling.Proofs.Sec4.Geometry
import ParetoPeeling.Proofs.Sec2.Durier

/-! # Efficiency in increasing mass coordinates -/

open Set Filter Metric

namespace ParetoPeeling

open Lemma23Counterexample (ellOne ellOne_apply)
open Prop43Refutation (openUL openUR openLL openLR abs_sub_mul_le abs_sub_mul_eq)

/-- Every open quadrant meets a set whose ℓ¹ Pareto hull has the query in its
interior. No finiteness or compactness of the set is needed. -/
theorem exists_mem_quadrant_of_interior_hull {S : Set Plane} {x : Plane}
    (hx : x ∈ interior (paretoHull ellOne S)) {s₀ s₁ : ℝ}
    (hs₀ : s₀ * s₀ = 1) (hs₁ : s₁ * s₁ = 1) :
    ∃ a ∈ S, s₀ * (a 0 - x 0) < 0 ∧ s₁ * (a 1 - x 1) < 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  set x' : Plane := pt (x 0 - s₀ * (ε / 2)) (x 1 - s₁ * (ε / 2)) with hx'
  have hx'0 : x' 0 = x 0 - s₀ * (ε / 2) := by simp only [hx', pt_zero]
  have hx'1 : x' 1 = x 1 - s₁ * (ε / 2) := by simp only [hx', pt_one]
  have hmem : x' ∈ paretoHull ellOne S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq := norm_sq_eq_coord (x' - x)
    have hd0 : (x' - x) 0 = -(s₀ * (ε / 2)) := by rw [PiLp.sub_apply, hx'0]; ring
    have hd1 : (x' - x) 1 = -(s₁ * (ε / 2)) := by rw [PiLp.sub_apply, hx'1]; ring
    rw [hd0, hd1] at hsq
    have hsq' : ‖x' - x‖ ^ 2 = ε ^ 2 / 2 := by
      rw [hsq]; linear_combination (ε / 2) ^ 2 * hs₀ + (ε / 2) ^ 2 * hs₁
    nlinarith [norm_nonneg (x' - x)]
  have hne : x ≠ x' := by
    intro h
    have h0 := congrArg (fun z : Plane => z 0) h
    rw [hx'0] at h0
    have hmul : s₀ * (ε / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · rw [h] at hs₀; norm_num at hs₀
    · linarith
  obtain ⟨a, ha, hlt⟩ := hmem x hne
  by_contra hnot
  push Not at hnot
  have hor : 0 ≤ s₀ * (a 0 - x 0) ∨ 0 ≤ s₁ * (a 1 - x 1) := by
    by_cases h : s₀ * (a 0 - x 0) < 0
    · exact Or.inr (hnot a ha h)
    · exact Or.inl (le_of_not_gt h)
  have he0 : s₀ * (a 0 - x' 0) = s₀ * (a 0 - x 0) + ε / 2 := by
    rw [hx'0]; nlinarith [hs₀]
  have he1 : s₁ * (a 1 - x' 1) = s₁ * (a 1 - x 1) + ε / 2 := by
    rw [hx'1]; nlinarith [hs₁]
  simp only [ellOne_apply, PiLp.sub_apply] at hlt
  have e0 : a 0 - x 0 = (a 0 - x' 0) - s₀ * (ε / 2) := by rw [hx'0]; ring
  have e1 : a 1 - x 1 = (a 1 - x' 1) - s₁ * (ε / 2) := by rw [hx'1]; ring
  rw [e0, e1] at hlt
  have b0 := abs_sub_mul_le (d := a 0 - x' 0) hs₀ (le_of_lt (half_pos hε))
  have b1 := abs_sub_mul_le (d := a 1 - x' 1) hs₁ (le_of_lt (half_pos hε))
  rcases hor with h | h
  · have eq0 := abs_sub_mul_eq hs₀ (show 0 < s₀ * (a 0 - x' 0) by linarith)
      (show ε / 2 ≤ s₀ * (a 0 - x' 0) by linarith)
    linarith
  · have eq1 := abs_sub_mul_eq hs₁ (show 0 < s₁ * (a 1 - x' 1) by linarith)
      (show ε / 2 ≤ s₁ * (a 1 - x' 1) by linarith)
    linarith

/-- The four-quadrant characterization of the interior ℓ¹ Pareto hull for
an arbitrary set. -/
theorem mem_interior_ellOne_hull_iff_quadrants (S : Set Plane) (x : Plane) :
    x ∈ interior (paretoHull ellOne S) ↔
      (S ∩ openUL x).Nonempty ∧ (S ∩ openUR x).Nonempty ∧
        (S ∩ openLL x).Nonempty ∧ (S ∩ openLR x).Nonempty := by
  constructor
  · intro hx
    obtain ⟨a1, ha1, h1, h1'⟩ := exists_mem_quadrant_of_interior_hull hx (s₀ := 1) (s₁ := -1)
      (by norm_num) (by norm_num)
    obtain ⟨a2, ha2, h2, h2'⟩ := exists_mem_quadrant_of_interior_hull hx (s₀ := -1) (s₁ := -1)
      (by norm_num) (by norm_num)
    obtain ⟨a3, ha3, h3, h3'⟩ := exists_mem_quadrant_of_interior_hull hx (s₀ := 1) (s₁ := 1)
      (by norm_num) (by norm_num)
    obtain ⟨a4, ha4, h4, h4'⟩ := exists_mem_quadrant_of_interior_hull hx (s₀ := -1) (s₁ := 1)
      (by norm_num) (by norm_num)
    exact ⟨⟨a1, ha1, by linarith, by linarith⟩, ⟨a2, ha2, by linarith, by linarith⟩,
      ⟨a3, ha3, by linarith, by linarith⟩, ⟨a4, ha4, by linarith, by linarith⟩⟩
  · rintro ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩
    exact Prop43Refutation.mem_interior_paretoHull_of_quadrants ha1 ha2 ha3 ha4

/-- Interior hulls of arbitrary sets are transported by increasing coordinate
homeomorphisms. -/
theorem coordinateHomeomorph_mem_interior_hull_general (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (S : Set Plane) (x : Plane) :
    coordinateHomeomorph A B x ∈ interior (paretoHull ellOne (coordinateHomeomorph A B '' S)) ↔
      x ∈ interior (paretoHull ellOne S) := by
  rw [mem_interior_ellOne_hull_iff_quadrants, mem_interior_ellOne_hull_iff_quadrants]
  simp [Set.nonempty_def, openUL, openUR, openLL, openLR, hA.lt_iff_lt, hB.lt_iff_lt]

/-- The inverse image of a bounded open convex domain under increasing
coordinate homeomorphisms is ℓ¹ Pareto efficient. -/
theorem coordinateHomeomorph_preimage_efficient (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (D : Set Plane)
    (hopen : IsOpen D) (hbounded : Bornology.IsBounded D) (hconv : Convex ℝ D) :
    IsParetoEfficient ellOne ((coordinateHomeomorph A B) ⁻¹' D) := by
  let T := coordinateHomeomorph A B
  have hDeff : IsParetoEfficient ellOne D := lemma41 thm21 ellOne D hopen hbounded hconv
  have himage : T '' closure (T ⁻¹' D) = closure D := by
    rw [T.image_closure, image_preimage_eq _ T.surjective]
  ext x
  have h := coordinateHomeomorph_mem_interior_hull_general A B hA hB (closure (T ⁻¹' D)) x
  change T x ∈ interior (paretoHull ellOne (T '' closure (T ⁻¹' D))) ↔ _ at h
  rw [himage, hDeff] at h
  exact h.symm

/-- The domain of Theorem B is Pareto efficient for the ℓ¹ norm. -/
theorem massCoordinates_preimage_efficient (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hαpos : ∀ t, 0 < α t)
    (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t MeasureTheory.volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t MeasureTheory.volume))
    (D : Set Plane) (hopen : IsOpen D) (hbounded : Bornology.IsBounded D) (hconv : Convex ℝ D) :
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) MeasureTheory.volume)
      (intervalIntegral β 0 (x 1) MeasureTheory.volume)
    IsParetoEfficient ellOne (T ⁻¹' D) := by
  exact coordinateHomeomorph_preimage_efficient
    (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
    (massPrimitive_strictMono hα hαpos) (massPrimitive_strictMono hβ hβpos) D hopen hbounded hconv

end ParetoPeeling
