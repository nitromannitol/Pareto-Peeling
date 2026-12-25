import ParetoPeeling.Steps.Sec3.IndependentSampleReindex
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Pairing independent iid sequences

Pairing two independent iid sequences coordinatewise produces an iid
sequence with the product law.
-/

open MeasureTheory ProbabilityTheory Set
namespace ParetoPeeling

/-- Two independent iid sequences, paired coordinatewise, have the iid
product law. -/
theorem prod_infinitePi_map_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p i => (p.1 i, p.2 i)) = Measure.infinitePi (fun _ : ℕ => μ.prod ν) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  let G : ((ℕ → α) × (ℕ → β)) → (ℕ → α × β) := fun p i => (p.1 i, p.2 i)
  have hG : Measurable G := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  change (P.prod Q).map G = Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  apply Measure.eq_infinitePi
  intro s t ht
  let H : ((ℕ → α) × (ℕ → β)) → (s → α × β) := fun p i => (p.1 i, p.2 i)
  let R : ((s → α) × (s → β)) → (s → α × β) := fun p i => (p.1 i, p.2 i)
  have hR : Measurable R := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hrestrictA : Measurable (fun x : ℕ → α => fun i : s => x i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
  have hrestrictB : Measurable (fun x : ℕ → β => fun i : s => x i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
  have hfinite : (P.prod Q).map H = Measure.pi (fun _ : s => μ.prod ν) := by
    calc
      _ = ((P.map (fun (x : ℕ → α) (i : s) => x i)).prod
          (Q.map (fun (x : ℕ → β) (i : s) => x i))).map R := by
        rw [Measure.map_prod_map _ _ hrestrictA hrestrictB, Measure.map_map hR
          (hrestrictA.prodMap hrestrictB)]
        rfl
      _ = _ := by
        change (((Measure.infinitePi fun _ : ℕ => μ).map s.restrict).prod
          ((Measure.infinitePi fun _ : ℕ => ν).map s.restrict)).map R = _
        rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
        exact (measurePreserving_arrowProdEquivProdArrow α β s (fun _ => μ) (fun _ => ν)).symm.map_eq
  have hT : MeasurableSet (Set.univ.pi (fun i : s => t i)) :=
    MeasurableSet.univ_pi (fun i => ht i)
  have hH : Measurable H := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply (i : ℕ)).comp measurable_fst).prodMk
      ((measurable_pi_apply (i : ℕ)).comp measurable_snd)
  have hpre : G ⁻¹' Set.pi (s : Set ℕ) t = H ⁻¹' Set.univ.pi (fun i : s => t i) := by
    ext p
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, Finset.mem_coe, H, G]
    constructor
    · intro h i
      exact h i i.property
    · intro h i hi
      exact h ⟨i, hi⟩
  rw [Measure.map_apply hG (.pi s.countable_toSet (fun i _ => ht i)), hpre,
    ← Measure.map_apply hH hT, hfinite, Measure.pi_pi]
  rw [Finset.univ_eq_attach]
  exact Finset.prod_attach s (fun i => (μ.prod ν) (t i))

end ParetoPeeling
