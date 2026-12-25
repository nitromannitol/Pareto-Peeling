import ParetoPeeling.Steps.Thm81.OrderedCellBound
import Mathlib.Data.Sym.Card
import Mathlib.Data.List.Sort

/-! Counting weakly ordered grid-cell sequences by multisets. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A coordinatewise nondecreasing sequence of grid cells is determined by
its multiset of coordinate values in each direction. -/
theorem card_ordered_grid_sequences_le (d n r : ℕ) :
    Fintype.card {f : Fin r → Fin d → Fin n // ∀ j, Monotone (fun i => f i j)} ≤
      (Nat.multichoose n r) ^ d := by
  classical
  let encode : {f : Fin r → Fin d → Fin n // ∀ j, Monotone (fun i => f i j)} →
      (Fin d → Sym (Fin n) r) := fun f j =>
        ⟨(List.ofFn (fun i => f.1 i j) : Multiset (Fin n)), by simp⟩
  have hinj : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    funext i j
    have hm : (List.ofFn (fun i => f.1 i j) : Multiset (Fin n)) =
        (List.ofFn (fun i => g.1 i j) : Multiset (Fin n)) :=
      congrArg Subtype.val (congrFun h j)
    have hp : (List.ofFn (fun i => f.1 i j)).Perm
        (List.ofFn (fun i => g.1 i j)) := Quotient.exact hm
    have hl := hp.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr (f.2 j))
      (List.sortedLE_ofFn_iff.mpr (g.2 j))
    exact congrFun (List.ofFn_injective hl) i
  calc
    _ ≤ Fintype.card (Fin d → Sym (Fin n) r) := Fintype.card_le_of_injective encode hinj
    _ = (Nat.multichoose n r) ^ d := by simp [Sym.card_sym_fin_eq_multichoose]

/-- The union bound for ordered grid candidates, with the number of candidates
estimated by stars and bars independently in each coordinate. -/
theorem poisson_real_ordered_grid_candidates_le {d n r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : MeasureTheory.Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ)
    (B : {f : Fin r → Fin d → Fin n // ∀ j, Monotone (fun i => f i j)} →
      Fin r → Set (Space d))
    (hB : ∀ a i, MeasurableSet (B a i)) (hfin : ∀ a i, μ (B a i) < ⊤)
    (hdisj : ∀ a, Pairwise (Function.onFun Disjoint (B a)))
    (E : Set Ω) (hE : E ⊆ {ω | ∃ a, ∀ i, (X ω ∩ B a i).Nonempty})
    (c : ℝ) (hc : 0 ≤ c) (hsmall : ∀ a i, (μ (B a i)).toReal ≤ c) :
    P.real E ≤ ((Nat.multichoose n r) ^ d : ℕ) * c ^ r := by
  calc
    P.real E ≤ (Fintype.card _ : ℝ) * c ^ r :=
      poisson_real_candidate_cells_uniform_le hX B hB hfin hdisj E hE c hsmall
    _ ≤ ((Nat.multichoose n r) ^ d : ℕ) * c ^ r := by
      gcongr
      exact_mod_cast card_ordered_grid_sequences_le d n r

end ParetoPeeling.HigherDim
