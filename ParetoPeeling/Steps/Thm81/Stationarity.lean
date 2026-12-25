import ParetoPeeling.Steps.Thm81.Chains
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Translation invariance of homogeneous Poisson clouds. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Translating a homogeneous Poisson cloud preserves its law. -/
theorem poisson_translate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X (volume : Measure (Space d))) (a : Space d) :
    IsPoissonPointProcess P (fun ω => (fun x => a + x) '' X ω) volume := by
  let e : Space d ≃ᵐ Space d := MeasurableEquiv.addLeft a
  have hvol (B : Set (Space d)) : volume (e ⁻¹' B) = volume B := by
    exact measure_preimage_add volume a B
  have hcount (B : Set (Space d)) (ω : Ω) :
      (((fun x => a + x) '' X ω) ∩ B).encard = (X ω ∩ e ⁻¹' B).encard := by
    change (e '' X ω ∩ B).encard = _
    rw [← Set.image_inter_preimage, e.injective.encard_image]
  constructor
  · intro B hB hfin
    simpa only [hcount] using hX.measurable_encard_inter (e ⁻¹' B) (hB.preimage e.measurable)
      (by rwa [hvol])
  · intro B hB hfin
    simpa only [hcount, hvol] using hX.hasLaw_encard_inter (e ⁻¹' B)
      (hB.preimage e.measurable) (by rwa [hvol])
  · intro k B hB hfin hdisj
    simpa only [hcount] using hX.iIndepFun_encard_inter k (fun i => e ⁻¹' B i)
      (fun i => (hB i).preimage e.measurable) (fun i => by simpa only [hvol] using hfin i)
      (fun i j hij => (hdisj hij).preimage e)

/-- Recentring by a vector also preserves the homogeneous Poisson specification. -/
theorem poisson_recenter {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X (volume : Measure (Space d))) (a : Space d) :
    IsPoissonPointProcess P (fun ω => (fun x => a + x) ⁻¹' X ω) volume := by
  have hsets : (fun ω => (fun x => a + x) ⁻¹' X ω) =
      (fun ω => (fun x => -a + x) '' X ω) := by
    funext ω
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · intro hx
      exact ⟨a + x, hx, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hsets]
  exact poisson_translate hX (-a)

/-- Joint count laws agree for two Poisson clouds with the same intensity. -/
theorem poisson_joint_counts_eq {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    {k : ℕ} (B : Fin k → Set (Space d)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, μ (B i) < ∞) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    P.map (fun ω i => (X ω ∩ B i).encard) =
      P'.map (fun ω i => (Y ω ∩ B i).encard) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (hX.measurable_encard_inter _ (hB i) (hfin i)).aemeasurable).1
      (hX.iIndepFun_encard_inter k B hB hfin hdisj)]
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (hY.measurable_encard_inter _ (hB i) (hfin i)).aemeasurable).1
      (hY.iIndepFun_encard_inter k B hB hfin hdisj)]
  congr 1
  funext i
  exact (hX.hasLaw_encard_inter _ (hB i) (hfin i)).map_eq.trans
    (hY.hasLaw_encard_inter _ (hB i) (hfin i)).map_eq.symm

/-- Events determined by finitely many disjoint cell counts have the same probability. -/
theorem poisson_joint_count_event_eq {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    {k : ℕ} (B : Fin k → Set (Space d)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, μ (B i) < ∞) (hdisj : Pairwise (Function.onFun Disjoint B))
    (U : Set (Fin k → ℕ∞)) (hU : MeasurableSet U) :
    P {ω | (fun i => (X ω ∩ B i).encard) ∈ U} =
      P' {ω | (fun i => (Y ω ∩ B i).encard) ∈ U} := by
  have hmX : Measurable (fun ω i => (X ω ∩ B i).encard) :=
    measurable_pi_lambda _ (fun i => hX.measurable_encard_inter _ (hB i) (hfin i))
  have hmY : Measurable (fun ω i => (Y ω ∩ B i).encard) :=
    measurable_pi_lambda _ (fun i => hY.measurable_encard_inter _ (hB i) (hfin i))
  change P ((fun ω i => (X ω ∩ B i).encard) ⁻¹' U) =
    P' ((fun ω i => (Y ω ∩ B i).encard) ⁻¹' U)
  rw [← Measure.map_apply hmX hU, ← Measure.map_apply hmY hU,
    poisson_joint_counts_eq hX hY B hB hfin hdisj]

end ParetoPeeling.HigherDim
