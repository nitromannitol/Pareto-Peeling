import ParetoPeeling.Steps.Sec3.HammersleyEventLaw
import ParetoPeeling.Steps.Sec3.FinitePointSum
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measurable embeddings of finite configurations

Injective measurable maps send finite configurations measurably to finite
configurations, so planar configurations can be encoded on the real line.
-/

open Set MeasureTheory ProbabilityTheory Filter
namespace ParetoPeeling

/-- Apply an injective map to every point of a finite configuration. -/
noncomputable def FinitePointConfiguration.mapEmbedding {α β : Type*}
    (f : α ↪ β) (A : FinitePointConfiguration α) : FinitePointConfiguration β :=
  ⟨A.points.map f⟩

/-- Counts of an injective image equal counts in the preimage. -/
theorem FinitePointConfiguration.count_mapEmbedding {α β : Type*}
    (f : α ↪ β) (A : FinitePointConfiguration α) (B : Set β) :
    (A.mapEmbedding f).count B = A.count (f ⁻¹' B) := by
  rw [count_eq_encard_inter, count_eq_encard_inter]
  have hpts : (((A.mapEmbedding f).points : Finset β) : Set β) = f '' (A.points : Set α) := by
    ext x
    simp [mapEmbedding]
  rw [hpts, ← Set.image_inter_preimage, f.injective.encard_image]

/-- A measurable injection induces a measurable map on finite configurations. -/
theorem FinitePointConfiguration.measurable_mapEmbedding {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α ↪ β) (hf : Measurable f) :
    Measurable (FinitePointConfiguration.mapEmbedding f) := by
  apply FinitePointConfiguration.measurable_iff.mpr
  intro B hB
  simp_rw [FinitePointConfiguration.count_mapEmbedding]
  exact FinitePointConfiguration.measurable_count (hf hB)

/-- The Euclidean plane admits a measurable encoding by real numbers. -/
noncomputable def planeRealEncoding : Plane ≃ᵐ ℝ := by
  have hplane : ¬ Countable Plane := by
    intro h
    letI : Countable Plane := h
    let f : ℝ → Plane := fun x => pt x 0
    have hf : Function.Injective f := by
      intro x y hxy
      have h0 := congrArg (fun z : Plane => z 0) hxy
      simpa [f] using h0
    exact (not_countable (α := ℝ)) hf.countable
  exact PolishSpace.measurableEquivOfNotCountable hplane (not_countable (α := ℝ))

/-- Encode a planar configuration as a real configuration. -/
noncomputable def FinitePointConfiguration.encodePlane (A : FinitePointConfiguration Plane) :
    FinitePointConfiguration ℝ := A.mapEmbedding planeRealEncoding.toEquiv.toEmbedding

/-- The real encoding of a planar configuration is measurable. -/
theorem FinitePointConfiguration.measurable_encodePlane :
    Measurable FinitePointConfiguration.encodePlane :=
  FinitePointConfiguration.measurable_mapEmbedding planeRealEncoding.toEquiv.toEmbedding
    planeRealEncoding.measurable

end ParetoPeeling
