import ParetoPeeling.Steps.Sec3.PoissonBoundedInsertion

/-! # Poisson insertion through finite coordinate tuples

Coordinate-tuple measurability gives an insertion formula for observables of
finite point sets without using the finite-set measurable structure.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- The next sample is independent of the tuple of preceding samples. -/
theorem indepFun_samplePrefix (n : ℕ) : IndepFun (fun Y : ℕ → α => Y n)
    (fun Y (i : Finset.range n) => Y i) (Measure.infinitePi fun _ : ℕ => ν) := by
  classical
  let S : Finset ℕ := {n}
  let T : Finset ℕ := Finset.range n
  have hdis : Disjoint S T := by simp [S, T]
  have hiid : iIndepFun (fun i (Y : ℕ → α) => Y i)
      (Measure.infinitePi fun _ : ℕ => ν) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hind := hiid.indepFun_finset S T hdis (fun i => measurable_pi_apply i)
  let a : S := ⟨n, by simp [S]⟩
  have h := hind.comp (measurable_pi_apply a) measurable_id
  simpa only [Function.comp_def, id_eq, a, T] using h


open Classical in
/-- Integrate the fresh sample independently using the prefix tuple. -/
theorem integral_fresh_sample_of_prefix (n : ℕ) (F : α → Finset α → ℝ)
    (hF : Measurable (fun p : α × ((Finset.range n) → α) =>
      F p.1 (insert p.1 (Finset.univ.image p.2))))
    (hint : Integrable (fun p : α × ((Finset.range n) → α) =>
      F p.1 (insert p.1 (Finset.univ.image p.2)))
      (ν.prod ((Measure.infinitePi fun _ : ℕ => ν).map (fun Y (i : Finset.range n) => Y i)))) :
    (∫ Y, F (Y n) (sampleFinset Y (n + 1))
      ∂(Measure.infinitePi fun _ : ℕ => ν)) =
    ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  classical
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  let A : (ℕ → α) → (Finset.range n → α) := fun Y i => Y i
  let X : (ℕ → α) → α := fun Y => Y n
  let H : α × (Finset.range n → α) → ℝ :=
    fun p => F p.1 (insert p.1 (Finset.univ.image p.2))
  have hA : Measurable A := measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
  have hX : Measurable X := measurable_pi_apply n
  have hpair : Measurable (fun Y => (X Y, A Y)) := hX.prodMk hA
  have hmap : Q.map (fun Y => (X Y, A Y)) = ν.prod (Q.map A) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hA.aemeasurable).mp
      (indepFun_samplePrefix ν n)]
    rw [Measure.infinitePi_map_eval]
  have hprefix (Y : ℕ → α) : Finset.univ.image (A Y) = sampleFinset Y n := by
    ext x
    simp [A, sampleFinset, eq_comm]
  have hsample (Y : ℕ → α) : sampleFinset Y (n + 1) = insert (Y n) (sampleFinset Y n) := by
    simp only [sampleFinset, Finset.range_add_one, Finset.image_insert]
  haveI : IsProbabilityMeasure (Q.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  calc
    _ = ∫ Y, H (X Y, A Y) ∂Q := by simp only [hsample, H, X, hprefix, Q]
    _ = ∫ p, H p ∂(ν.prod (Q.map A)) := by
      rw [← hmap, integral_map hpair.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ S, ∫ x, H (x, S) ∂ν ∂(Q.map A) := integral_prod_symm _ hint
    _ = ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν ∂Q := by
      rw [integral_map hA.aemeasurable hint.integral_prod_right.aestronglyMeasurable]
      simp only [hprefix, Q]

end ParetoPeeling

namespace ParetoPeeling

noncomputable local instance : DecidableEq Plane := Classical.decEq Plane

/-- The finite planar Poisson point insertion formula for bounded observables
whose evaluations on finite coordinate tuples are measurable. -/
theorem integral_sum_poisson_points_insertion_of_prefix
    (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (F : Plane → Finset Plane → ℝ) (C : ℝ)
    (hsec : ∀ n i, Measurable (fun Y : ℕ → Plane => F (Y i) (sampleFinset Y n)))
    (hF : ∀ n, Measurable (fun p : Plane × (Finset.range n → Plane) =>
      F p.1 (insert p.1 (Finset.univ.image p.2))))
    (hbound : ∀ x s, ‖F x s‖ ≤ C) :
    (∫ p : ℕ × (ℕ → Plane), ∑ x ∈ sampleFinset p.2 p.1,
      F x (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ∫ n, ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  have hint : ∀ n i, i ∈ Finset.range (n + 1) → Integrable
      (fun Y : ℕ → Plane => F (Y i) (sampleFinset Y (n + 1))) Q := by
    intro n i _
    exact (integrable_const C).mono' (hsec (n + 1) i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Y => hbound _ _)
  have hmeas : Measurable (fun p : ℕ × (ℕ → Plane) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1)) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun Y : ℕ → Plane => ∑ i ∈ Finset.range n, F (Y i) (sampleFinset Y n))
    exact Finset.measurable_sum _ fun i _ => hsec n i
  have hc : Integrable (fun p : ℕ × (ℕ → Plane) => (p.1 : ℝ) * C)
      ((poissonMeasure r).prod Q) :=
    ((HigherDim.integrable_natCast_poisson r).mul_const C).comp_fst Q
  have hsum : Integrable (fun p : ℕ × (ℕ → Plane) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1))
      ((poissonMeasure r).prod Q) := by
    apply hc.mono' hmeas.aestronglyMeasurable
    filter_upwards with p
    calc
      ‖∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1)‖ ≤
          ∑ i ∈ Finset.range p.1, ‖F (p.2 i) (sampleFinset p.2 p.1)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range p.1, C := Finset.sum_le_sum fun i _ => hbound _ _
      _ = (p.1 : ℝ) * C := by simp
  have hm : Measurable (fun p : ℕ × (ℕ → Plane) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))) := by
    apply measurable_from_prod_countable_right
    intro n
    exact hsec (n + 1) n
  have hshift : Integrable (fun p : ℕ × (ℕ → Plane) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))) ((poissonMeasure r).prod Q) :=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _ _)
  have hprod (n : ℕ) : Integrable (fun p : Plane × (Finset.range n → Plane) =>
      F p.1 (insert p.1 (Finset.univ.image p.2)))
      (ν.prod (Q.map (fun Y (i : Finset.range n) => Y i))) := by
    have hA : Measurable (fun Y : ℕ → Plane => fun i : Finset.range n => Y i) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
    haveI : IsProbabilityMeasure (Q.map (fun Y (i : Finset.range n) => Y i)) :=
      Measure.isProbabilityMeasure_map hA.aemeasurable
    exact (integrable_const C).mono' (hF n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _ _)
  rw [integral_sum_sampleFinset_eq_index r ν hna F]
  calc
    _ = (r : ℝ) * ∫ p : ℕ × (ℕ → Plane),
        F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))
        ∂((poissonMeasure r).prod Q) :=
      integral_sum_poisson_sample_eq ν r F hint hsum hshift
    _ = (r : ℝ) * ∫ n, ∫ Y, F (Y n) (sampleFinset Y (n + 1)) ∂Q ∂(poissonMeasure r) := by
      rw [integral_prod _ hshift]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with n
      exact integral_fresh_sample_of_prefix ν n F (hF n) (hprod n)

end ParetoPeeling
