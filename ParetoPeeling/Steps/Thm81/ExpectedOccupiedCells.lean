import ParetoPeeling.Steps.Thm81.OccupiedCellCount
import ParetoPeeling.Steps.Thm81.PoissonOccupancyLower
import ParetoPeeling.Steps.Thm81.NormalizedShapeProperties

/-! Expected chain lower bounds from occupied ordered cells. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- The expected number of occupied ordered cells bounds the expected longest
chain from below. Independence of the cell occupancies is not needed. -/
theorem poisson_expected_chain_ge_occupied_cells {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (k : Fin d) (s : Bool) (V : Set (Space d)) (hV : MeasurableSet V)
    (hbounded : Bornology.IsBounded V) (B : Fin n → Set (Space d))
    (hB : ∀ i, MeasurableSet (B i)) (hsub : ∀ i, B i ⊆ V)
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (horder : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j,
      ConeLE (linfCone k s) x y) :
    ∑ i, P.real {ω | (X ω ∩ B i).Nonempty} ≤
      ∫ ω, ((coneLongestChain (linfCone k s) (X ω ∩ V)).toNat : ℝ) ∂P := by
  classical
  let E : Fin n → Set Ω := fun i => {ω | (X ω ∩ B i).Nonempty}
  have hfin (i : Fin n) : volume (B i) < ∞ :=
    (measure_mono (hsub i)).trans_lt hbounded.measure_lt_top
  have hE (i : Fin n) : MeasurableSet (E i) := by
    convert (measurableSet_singleton (0 : ℕ∞)).compl.preimage
      (hX.measurable_encard_inter _ (hB i) (hfin i)) using 1
    ext ω
    simp only [E, mem_setOf_eq, mem_preimage, mem_compl_iff, mem_singleton_iff,
      Set.encard_ne_zero]
  let f : Fin n → Ω → ℝ := fun i => (E i).indicator 1
  have hf (i : Fin n) : Integrable (f i) P :=
    (integrable_const (1 : ℝ)).indicator (hE i)
  have hsum : Integrable (fun ω => ∑ i, f i ω) P :=
    integrable_finsetSum _ (fun i _ => hf i)
  have hchain := poisson_volume_linf_chain_integrable hX V hV hbounded k s
  have hpoint : ∀ᵐ ω ∂P, (∑ i, f i ω) ≤
      ((coneLongestChain (linfCone k s) (X ω ∩ V)).toNat : ℝ) := by
    filter_upwards [poisson_ae_finite_inter hX hV hbounded.measure_lt_top] with ω hfinite
    have htop : coneLongestChain (linfCone k s) (X ω ∩ V) ≠ ⊤ := by
      rw [coneLongestChain_eq_chainHeight]
      exact Set.chainHeight_ne_top_of_finite _ _ hfinite
    have hcount := coneLongestChain_ge_occupied_cell_count (linfCone k s) (X ω ∩ V)
      B hdisj horder
    have heq (i : Fin n) : ((X ω ∩ V) ∩ B i).Nonempty ↔ (X ω ∩ B i).Nonempty := by
      constructor
      · rintro ⟨x, ⟨⟨hx, _⟩, hb⟩⟩
        exact ⟨x, hx, hb⟩
      · rintro ⟨x, hx, hb⟩
        exact ⟨x, ⟨hx, hsub i hb⟩, hb⟩
    have hnat : ((Finset.univ : Finset (Fin n)).filter fun i => (X ω ∩ B i).Nonempty).card ≤
        (coneLongestChain (linfCone k s) (X ω ∩ V)).toNat := by
      have hset : {i : Fin n | ((X ω ∩ V) ∩ B i).Nonempty} =
          (((Finset.univ : Finset (Fin n)).filter fun i =>
            (X ω ∩ B i).Nonempty) : Set (Fin n)) := by
        ext i
        simp [heq]
      rw [hset, Set.encard_coe_eq_coe_finsetCard] at hcount
      have hh : (((Finset.univ : Finset (Fin n)).filter fun i =>
          (X ω ∩ B i).Nonempty).card : ℕ∞) ≤
          coneLongestChain (linfCone k s) (X ω ∩ V) := hcount
      exact (ENat.coe_le_coe).mp (by simpa [ENat.coe_toNat htop] using hh)
    have hsum_eq : (∑ i, f i ω) =
        (((Finset.univ : Finset (Fin n)).filter fun i => (X ω ∩ B i).Nonempty).card : ℝ) := by
      simpa only [f, E, Set.indicator_apply, mem_setOf_eq, Pi.one_apply] using
        (Finset.sum_boole (R := ℝ) (fun i : Fin n => (X ω ∩ B i).Nonempty) Finset.univ)
    rw [hsum_eq]
    exact_mod_cast hnat
  have hint := integral_mono_ae hsum hchain hpoint
  rw [integral_finsetSum _ (fun i _ => hf i)] at hint
  have heq : (∑ i, ∫ ω, f i ω ∂P) = ∑ i, P.real (E i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact integral_indicator_one (hE i)
  rw [heq] at hint
  exact hint

/-- Ordered cells of uniformly positive volume give a linear lower bound on
the normalized cone-chain shape. -/
theorem normalizedConeShape_ge_ordered_cells {d n : ℕ}
    (k : Fin d) (s : Bool) (g : (Fin d × Bool) → Space d → ℝ)
    (hg : HasNormalizedConeShapes g) (q : Space d) (hq : q ∈ linfCone k s)
    (B : Fin n → Set (Space d)) (hB : ∀ i, MeasurableSet (B i))
    (hsub : ∀ i, B i ⊆ coneInterval (linfCone k s) q)
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (horder : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j,
      ConeLE (linfCone k s) x y)
    (a : ℝ) (ha : ∀ i, a ≤ (volume (B i)).toReal) :
    (n : ℝ) * (1 - Real.exp (-a)) ≤ g (k, s) q := by
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := exists_poisson_volume k
  letI := mΩ
  letI := hP
  have hV := isClosed_coneInterval_linf k s q |>.measurableSet
  have hbounded := isBounded_coneInterval_linf k s q
  have hsum : (n : ℝ) * (1 - Real.exp (-a)) ≤
      ∑ i, P.real {ω | (X ω ∩ B i).Nonempty} := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      poisson_real_cell_occupied_ge hX (B i) (hB i)
        ((measure_mono (hsub i)).trans_lt hbounded.measure_lt_top) a (ha i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hchain := poisson_expected_chain_ge_occupied_cells hX k s _ hV hbounded B hB hsub hdisj horder
  have hshape := expected_chain_le_expectedConeShape k s hX q hq
  rw [normalizedConeShape_eq_expected k s g hg hX q hq]
  exact hsum.trans (hchain.trans hshape)

end ParetoPeeling.HigherDim
