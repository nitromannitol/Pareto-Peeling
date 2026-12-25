import ParetoPeeling.Statements.Thm11General
import ParetoPeeling.Infra.ParetoHull

/-! # Finite-witness stability under infima -/

open Set
open scoped Pointwise

namespace ParetoPeeling

/-- The pointwise infimum of a nonempty family of finite-witness functions,
when bounded below at every point, has the finite-witness property. This is
the order-theoretic stability used for inf-convolution. -/
theorem hasFiniteWitnessProperty_sInf {ι : Type*} [Nonempty ι]
    (φ : PlanarNorm) (b : ι → Plane → ℝ)
    (hb : ∀ i, HasFiniteWitnessProperty φ (b i))
    (hbelow : ∀ x, BddBelow (Set.range fun i => b i x)) :
    HasFiniteWitnessProperty φ (fun x => sInf (Set.range fun i => b i x)) := by
  classical
  intro F hF x hx
  let g : Plane → ℝ := fun x => sInf (Set.range fun i => b i x)
  obtain ⟨z, hz, hmin⟩ := F.exists_min_image g hF
  refine ⟨z, hz, ?_⟩
  change g z ≤ sInf (Set.range fun i => b i x)
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  obtain ⟨w, hw, hwle⟩ := hb i F hF x hx
  exact (hmin w hw).trans ((csInf_le (hbelow w) (Set.mem_range_self i)).trans hwle)

/-- Translations in space and addition of a constant preserve the
finite-witness property. -/
theorem HasFiniteWitnessProperty.translate {φ : PlanarNorm} {b : Plane → ℝ}
    (hb : HasFiniteWitnessProperty φ b) (q : Plane) (c : ℝ) :
    HasFiniteWitnessProperty φ (fun x => b (x - q) + c) := by
  classical
  intro F hF x hx
  let G := F.image (fun z => z - q)
  have hG : (G : Set Plane) = (-q) +ᵥ (F : Set Plane) := by
    ext z
    simp only [G, Finset.coe_image, Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem,
      neg_neg, vadd_eq_add]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have : a - q + q = a := by abel
      simpa [this] using ha
    · intro hz
      exact ⟨z + q, by simpa [add_comm] using hz, by abel⟩
  have hxG : x - q ∈ interior (paretoHull φ (G : Set Plane)) := by
    rw [hG, paretoHull_vadd, interior_vadd]
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simpa [vadd_eq_add, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx
  obtain ⟨z, hz, hzle⟩ := hb G (hF.image _) (x - q) hxG
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨w, hw, ?_⟩
  dsimp
  linarith

/-- Inf-convolution preserves the finite-witness property for nonnegative
functions and a positive regularization parameter. -/
theorem hasFiniteWitnessProperty_infConvolution {φ : PlanarNorm} {b : Plane → ℝ}
    (hb : HasFiniteWitnessProperty φ b) (hnonneg : ∀ x, 0 ≤ b x)
    {ε : ℝ} (hε : 0 < ε) :
    HasFiniteWitnessProperty φ (fun x =>
      sInf (Set.range fun q : Plane => b (x - q) + ‖q‖ ^ 2 / (2 * ε))) := by
  apply hasFiniteWitnessProperty_sInf φ
    (fun q x => b (x - q) + ‖q‖ ^ 2 / (2 * ε))
  · intro q
    exact hb.translate q _
  · intro x
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    have := hnonneg (x - q)
    positivity

end ParetoPeeling
