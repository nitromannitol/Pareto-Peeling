import ParetoPeeling.Steps.Thm81.DiagonalOrderedBoxes

/-! Transport of ordered boxes through cone generator coordinates. -/

open Set MeasureTheory
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- A diagonal box transported by an invertible system of cone generators. -/
noncomputable def generatorOrderBox {d n : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (u : Fin d → ℝ) (i : Fin n) : Set (Space d) := e '' diagonalOrderBox u i

/-- Transported generator-coordinate boxes are measurable. -/
theorem measurableSet_generatorOrderBox {d n : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (u : Fin d → ℝ) (i : Fin n) : MeasurableSet (generatorOrderBox e u i) := by
  exact e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
    (measurableSet_diagonalOrderBox u i)

/-- A generator-coordinate box lies in its cone interval when nonnegative
generator coordinates map into the cone. -/
theorem generatorOrderBox_subset {d n : ℕ} (K : Set (Space d))
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ K)
    (u : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j) (i : Fin n) :
    generatorOrderBox e u i ⊆ coneInterval K (e (fun j => (n : ℝ) * u j)) := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' := diagonalOrderBox_subset u hu i hz
  constructor
  · exact he z hz'.1
  · rw [← map_sub]
    apply he
    intro j
    exact sub_nonneg.mpr (hz'.2 j)

/-- Transported diagonal boxes inherit the cone ordering. -/
theorem generatorOrderBox_order {d n : ℕ} (K : Set (Space d))
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ K)
    (u : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j)
    (i j : Fin n) (hij : i < j) (x : Space d) (hx : x ∈ generatorOrderBox e u i)
    (y : Space d) (hy : y ∈ generatorOrderBox e u j) : ConeLE K x y := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  change e w - e z ∈ K
  rw [← map_sub]
  apply he
  intro a
  exact sub_nonneg.mpr (diagonalOrderBox_order u hu i j hij z w hz hw a)

/-- Injective generator coordinates preserve disjointness of the boxes. -/
theorem generatorOrderBox_disjoint {d n : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (u : Fin d → ℝ) (k : Fin d) (hk : 0 < u k) :
    Pairwise (Function.onFun Disjoint (generatorOrderBox (n := n) e u)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
  have hzw : z = w := e.injective (hzx.trans hwx.symm)
  exact Set.disjoint_left.mp (diagonalOrderBox_disjoint u k hk hij) hz (hzw ▸ hw)

/-- The volume of a generator-coordinate box is the coordinate-box volume
multiplied by the absolute determinant of the generator map. -/
theorem volume_generatorOrderBox {d n : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (u : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j) (i : Fin n) :
    (volume (generatorOrderBox e u i)).toReal =
      |LinearMap.det ((e.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))) :
        (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| * ∏ j, (u j / 3) := by
  let A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    e.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
  have hmeas : MeasurableSet (A '' diagonalOrderBox u i) :=
    A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (measurableSet_diagonalOrderBox u i)
  have hset : generatorOrderBox e u i =
      (WithLp.ofLp : Space d → (Fin d → ℝ)) ⁻¹' (A '' diagonalOrderBox u i) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, heq⟩
      refine ⟨z, hz, ?_⟩
      apply PiLp.ext
      intro j
      exact congrFun heq j
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet]
  change (volume ((A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) '' diagonalOrderBox u i)).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), volume_diagonalOrderBox u hu i]

/-- Generator boxes give a quantitative lower bound on the normalized chain shape. -/
theorem normalizedConeShape_ge_generator_boxes {d n : ℕ} (k : Fin d) (s : Bool)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] Space d)
    (he : ∀ z : Fin d → ℝ, 0 ≤ z → e z ∈ linfCone k s)
    (u : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j) (j : Fin d) (hj : 0 < u j) :
    (n : ℝ) * (1 - Real.exp (-
      (|LinearMap.det ((e.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))) :
        (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| * ∏ a, (u a / 3)))) ≤
      g (k, s) (e (fun a => (n : ℝ) * u a)) := by
  let q := e (fun a => (n : ℝ) * u a)
  have hq : q ∈ linfCone k s := by
    apply he
    intro a
    exact mul_nonneg (Nat.cast_nonneg _) (hu a)
  apply normalizedConeShape_ge_ordered_cells k s g hg q hq (generatorOrderBox e u)
    (measurableSet_generatorOrderBox e u) (generatorOrderBox_subset _ e he u hu)
    (generatorOrderBox_disjoint e u j hj)
    (generatorOrderBox_order _ e he u hu)
  intro i
  exact (volume_generatorOrderBox e u hu i).ge

end ParetoPeeling.HigherDim
