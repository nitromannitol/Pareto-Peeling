import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Real.Basic

/-! # Compact minimization of lower semicontinuous functions

Partial minimization over a compact nonempty space preserves lower
semicontinuity. This is used for convex distance to a compact set.
-/

open Set

namespace ParetoPeeling.HigherDim

/-- The infimum over a compact nonempty parameter space of a jointly lower
semicontinuous real function is lower semicontinuous. -/
theorem lowerSemicontinuous_sInf_compact
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y] (f : X × Y → ℝ) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x => sInf (Set.range fun y => f (x, y))) := by
  have hminimum (x : X) : ∃ z : Y,
      sInf (Set.range fun y => f (x, y)) = f (x, z) ∧
        ∀ y, f (x, z) ≤ f (x, y) := by
    have hlsc : LowerSemicontinuous (fun y => f (x, y)) := by
      simpa only [Function.comp_def, id_eq] using
        hf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨z, -, hmin⟩ :=
      (hlsc.lowerSemicontinuousOn Set.univ).exists_isMinOn
        Set.univ_nonempty isCompact_univ
    have hleast : IsLeast (Set.range fun y => f (x, y)) (f (x, z)) := by
      refine ⟨⟨z, rfl⟩, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact hmin (Set.mem_univ y)
    exact ⟨z, hleast.csInf_eq, fun y => hmin (Set.mem_univ y)⟩
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  have hc : IsClosed (Prod.fst '' (f ⁻¹' Iic c)) :=
    isClosedMap_fst_of_compactSpace _ (hf.isClosed_preimage c)
  have heq : (fun x => sInf (Set.range fun y => f (x, y))) ⁻¹' Iic c =
      Prod.fst '' (f ⁻¹' Iic c) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, -⟩ := hminimum x
      refine ⟨(x, z), ?_, rfl⟩
      change f (x, z) ≤ c
      change sInf (Set.range fun y => f (x, y)) ≤ c at hx
      rwa [hz] at hx
    · rintro ⟨⟨x', y⟩, hy, rfl⟩
      obtain ⟨z, hz, hmin⟩ := hminimum x'
      change sInf (Set.range fun y => f (x', y)) ≤ c
      rw [hz]
      exact (hmin y).trans hy
  rwa [heq]

end ParetoPeeling.HigherDim
