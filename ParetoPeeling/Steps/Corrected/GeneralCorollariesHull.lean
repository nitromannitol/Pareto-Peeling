import ParetoPeeling.Steps.Corrected.GeneralCorollariesTransport
import ParetoPeeling.Proofs.Sec4.Prop43Refutation

/-! # Pareto peeling in increasing coordinates -/

open Set

namespace ParetoPeeling

open Lemma23Counterexample (ellOne)
open Prop43Refutation (openUL openUR openLL openLR)

@[simp] theorem coordinateHomeomorph_apply_zero (A B : ℝ ≃ₜ ℝ) (x : Plane) :
    (coordinateHomeomorph A B x) 0 = A (x 0) := rfl

@[simp] theorem coordinateHomeomorph_apply_one (A B : ℝ ≃ₜ ℝ) (x : Plane) :
    (coordinateHomeomorph A B x) 1 = B (x 1) := rfl

/-- Increasing coordinate homeomorphisms carry the interior of the ℓ¹ Pareto
hull of a finite set onto the corresponding interior of its image. -/
theorem coordinateHomeomorph_mem_interior_hull (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (F : Set Plane) (hF : F.Finite) (x : Plane) :
    coordinateHomeomorph A B x ∈ interior (paretoHull ellOne (coordinateHomeomorph A B '' F)) ↔
      x ∈ interior (paretoHull ellOne F) := by
  rw [Prop43Refutation.prop43RefQuadrantHullStep_holds _ (hF.image _) _,
    Prop43Refutation.prop43RefQuadrantHullStep_holds _ hF _]
  simp [Set.nonempty_def, openUL, openUR, openLL, openLR, hA.lt_iff_lt, hB.lt_iff_lt]

/-- Every interior peel of a finite cloud is preserved by increasing coordinate
homeomorphisms. -/
theorem coordinateHomeomorph_mem_interior_peel (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (F : Set Plane) (hF : F.Finite) (k : ℕ)
    (x : Plane) :
    coordinateHomeomorph A B x ∈ interior (peel ellOne (coordinateHomeomorph A B '' F) k) ↔
      x ∈ interior (peel ellOne F k) := by
  let T := coordinateHomeomorph A B
  induction k generalizing x with
  | zero => simp [peel]
  | succ k ih =>
    change T x ∈ interior (paretoHull ellOne (T '' F ∩ interior (peel ellOne (T '' F) k))) ↔
      x ∈ interior (paretoHull ellOne (F ∩ interior (peel ellOne F k)))
    have hsets : T '' F ∩ interior (peel ellOne (T '' F) k) =
        T '' (F ∩ interior (peel ellOne F k)) := by
      ext y
      obtain ⟨z, rfl⟩ := T.surjective y
      simp only [Set.mem_inter_iff, T.injective.mem_set_image]
      exact and_congr_right fun _ => ih z
    rw [hsets]
    exact coordinateHomeomorph_mem_interior_hull A B hA hB _ (hF.subset inter_subset_left) x

/-- The ℓ¹ peeling height is invariant under increasing coordinate
homeomorphisms for every finite cloud. -/
theorem coordinateHomeomorph_height (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (F : Set Plane) (hF : F.Finite) (x : Plane) :
    height ellOne (coordinateHomeomorph A B '' F) (coordinateHomeomorph A B x) =
      height ellOne F x := by
  simp only [height, coordinateHomeomorph_mem_interior_peel A B hA hB F hF]

/-- The rescaled finite-cloud heights obey the same invariance. -/
theorem coordinateHomeomorph_rescaledHeight (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (F : Set Plane) (hF : F.Finite)
    (n : ℕ) (x : Plane) :
    rescaledHeight ellOne n (coordinateHomeomorph A B '' F) (coordinateHomeomorph A B x) =
      rescaledHeight ellOne n F x := by
  simp only [rescaledHeight, heightReal, coordinateHomeomorph_height A B hA hB F hF]

/-- Exact height transport for the mass coordinates of Theorem B. -/
theorem massCoordinates_rescaledHeight (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hαpos : ∀ t, 0 < α t)
    (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t MeasureTheory.volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t MeasureTheory.volume))
    (F : Set Plane) (hF : F.Finite) (n : ℕ) (x : Plane) :
    let T : Plane → Plane := fun z => pt (intervalIntegral α 0 (z 0) MeasureTheory.volume)
      (intervalIntegral β 0 (z 1) MeasureTheory.volume)
    rescaledHeight ellOne n (T '' F) (T x) = rescaledHeight ellOne n F x := by
  exact coordinateHomeomorph_rescaledHeight
    (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
    (massPrimitive_strictMono hα hαpos) (massPrimitive_strictMono hβ hβpos) F hF n x

end ParetoPeeling
