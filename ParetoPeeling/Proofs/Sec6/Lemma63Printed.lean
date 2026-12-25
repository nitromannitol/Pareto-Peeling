import ParetoPeeling.Statements.Section6
import ParetoPeeling.Proofs.Sec4.Prop43Refutation

/-! # Refutation of Lemma 6.3 as printed

A finite `ℓ¹` configuration satisfies the printed hypotheses at `x = z = 0`, while
its conclusion counts the point at the endpoint of the rectangle. -/

open Set
open scoped Pointwise

namespace ParetoPeeling
namespace Lemma63Printed

open Lemma23Counterexample (ellOne)
open Prop43Refutation

noncomputable def configuration : Set Plane :=
  {0, pt 2 2, pt (1 / 2) 2, pt 2 (1 / 2), pt (-2) (1 / 2), pt (-2) 2,
    pt (1 / 2) (-2), pt 2 (-2)}

lemma finite_configuration : configuration.Finite := by
  simp [configuration]

lemma zero_mem : (0 : Plane) ∈ configuration := by
  simp [configuration]

lemma height_zero : height ellOne configuration 0 = 0 := by
  apply height_eq_zero_of_not_mem_interior
  intro h
  obtain ⟨a, ha, h0, h1⟩ := exists_mem_quadrant finite_configuration h
    (s₀ := 1) (s₁ := 1) (by norm_num) (by norm_num)
  simp only [one_mul, PiLp.zero_apply, sub_zero] at h0 h1
  simp only [configuration, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at *

lemma height_one (x : Plane)
    (hUL : (configuration ∩ openUL x).Nonempty)
    (hUR : (configuration ∩ openUR x).Nonempty)
    (hLL : (configuration ∩ openLL x).Nonempty)
    (hLR : (configuration ∩ openLR x).Nonempty) :
    1 ≤ height ellOne configuration x := by
  obtain ⟨a, ha⟩ := hUL
  obtain ⟨b, hb⟩ := hUR
  obtain ⟨c, hc⟩ := hLL
  obtain ⟨d, hd⟩ := hLR
  exact (mem_interior_paretoHull_iff_one_le_height _ _).1
    (mem_interior_paretoHull_of_quadrants ha hb hc hd)

lemma witness_heights :
    1 ≤ height ellOne configuration (pt 1 1) ∧
    1 ≤ height ellOne configuration (pt (-1) 1) ∧
    1 ≤ height ellOne configuration (pt 1 (-1)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply height_one
    · refine ⟨pt (1 / 2) 2, ?_⟩
      norm_num [configuration, openUL]
    · refine ⟨pt 2 2, ?_⟩
      norm_num [configuration, openUR]
    · refine ⟨0, ?_⟩
      norm_num [configuration, openLL]
    · refine ⟨pt 2 (1 / 2), ?_⟩
      norm_num [configuration, openLR]
  · apply height_one
    · refine ⟨pt (-2) 2, ?_⟩
      norm_num [configuration, openUL]
    · refine ⟨pt (1 / 2) 2, ?_⟩
      norm_num [configuration, openUR]
    · refine ⟨pt (-2) (1 / 2), ?_⟩
      norm_num [configuration, openLL]
    · refine ⟨0, ?_⟩
      norm_num [configuration, openLR]
  · apply height_one
    · refine ⟨0, ?_⟩
      norm_num [configuration, openUL]
    · refine ⟨pt 2 (1 / 2), ?_⟩
      norm_num [configuration, openUR]
    · refine ⟨pt (1 / 2) (-2), ?_⟩
      norm_num [configuration, openLL]
    · refine ⟨pt 2 (-2), ?_⟩
      norm_num [configuration, openLR]

lemma hypotheses :
    ∃ y₁ y₂p y₂m : Plane,
      y₁ ∈ ⋂ z' ∈ rect (0 : Plane) 0, z' +ᵥ interior (ellOne.flatCone cornerUR) ∧
      y₂p ∈ ⋂ z' ∈ rect (0 : Plane) 0, z' +ᵥ interior (ellOne.facetCone cornerUR) ∧
      y₂m ∈ ⋂ z' ∈ rect (0 : Plane) 0, z' +ᵥ -interior (ellOne.facetCone cornerUR) ∧
      height ellOne configuration 0 + 1 ≤
        min (height ellOne configuration y₁) (min (height ellOne configuration y₂p)
          (height ellOne configuration y₂m)) := by
  have hz : ∀ z : Plane, z ∈ rect 0 0 → z = 0 := by
    intro z hz
    simp only [rect, Set.mem_setOf_eq, PiLp.zero_apply] at hz
    apply plane_ext_iff.2
    constructor <;> simp only [PiLp.zero_apply] <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  refine ⟨pt 1 1, pt (-1) 1, pt 1 (-1), ?_, ?_, ?_, ?_⟩
  · simp only [Set.mem_iInter]
    intro z hrect
    have heq := hz z hrect
    subst z
    simpa using (mem_interior_flatCone_cornerUR (q := pt 1 1) (by simp) (by simp))
  · simp only [Set.mem_iInter]
    intro z hrect
    have heq := hz z hrect
    subst z
    simpa using (mem_interior_facetCone_cornerUR (q := pt (-1) 1) (by simp) (by simp))
  · simp only [Set.mem_iInter]
    intro z hrect
    have heq := hz z hrect
    subst z
    simp only [zero_vadd, Set.mem_neg]
    exact mem_interior_facetCone_cornerUR (by simp) (by simp)
  · rw [height_zero, zero_add, le_min_iff, le_min_iff]
    exact witness_heights

end Lemma63Printed

open Lemma63Printed

/-- The complete printed statement of Lemma 6.3 is false. -/
theorem not_lemma63ForcePeelStmt : ¬ Lemma63ForcePeelStmt := by
  intro h
  apply not_lemma63_conclusion_of_mem zero_mem (height_ne_top finite_configuration 0)
  exact h Lemma23Counterexample.ellOne configuration finite_configuration 0
    Prop43Refutation.cornerUR Prop43Refutation.cornerUR_mem
    Prop43Refutation.flatCone_cornerUR 0 (by simp [CompLE]) hypotheses

#print axioms not_lemma63ForcePeelStmt

end ParetoPeeling
