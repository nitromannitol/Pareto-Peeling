import ParetoPeeling.Steps.Sec3.HammersleyMeanFatou
import ParetoPeeling.Steps.Sec3.HammersleyPartitionEstimate

/-! # Near-characteristic partitions

Choosing stationary intensities just below their characteristic values
approximates the square-root partition sums.
-/

open MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- A subcharacteristic rate produces a fraction of the reciprocal
square-root contribution of a partition interval. -/
theorem nearCharacteristic_contribution (x k θ : ℝ) (hx : 0 < x) (hk : 0 < k) :
    (θ / Real.sqrt (x / k)) * (1 / k) = θ * (1 / Real.sqrt (x * k)) := by
  have hq : 0 < x / k := div_pos hx hk
  have hs : 0 < Real.sqrt (x / k) := Real.sqrt_pos.2 hq
  have hs2 : (Real.sqrt (x / k)) ^ 2 = x / k := Real.sq_sqrt hq.le
  have hsqrt : Real.sqrt (x * k) = Real.sqrt (x / k) * k := by
    apply (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg hx.le hk.le)
      (mul_nonneg hs.le hk.le)).2
    field_simp at hs2 ⊢
    nlinarith
  rw [hsqrt]
  field_simp

/-- A rate obtained by shrinking the critical square-root rate has its
characteristic strictly to the right of the interval endpoint. -/
theorem nearCharacteristic_rate (q θ : ℝ) (hq : 0 < q) (hθ : 0 < θ) (hθ1 : θ < 1) :
    0 < θ / Real.sqrt q ∧ q < 1 / ((θ / Real.sqrt q) * (θ / Real.sqrt q)) := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hs2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq.le
  have hg : 0 < θ / Real.sqrt q := div_pos hθ hs
  refine ⟨hg, ?_⟩
  apply (lt_div_iff₀ (mul_pos hg hg)).2
  have hθsq : θ * θ < 1 := by nlinarith
  have hprod : q * ((θ / Real.sqrt q) * (θ / Real.sqrt q)) = θ * θ := by
    field_simp
    nlinarith [hs2]
  rwa [hprod]

/-- For any finite equal partition, the normalized mean square-chain count
at integer times eventually exceeds every strict lower bound on the
reciprocal square-root partition sum. -/
theorem IsPoissonPointProcess.eventually_sqrt_partition_lower_mean_integer
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (k : ℕ) (hk : 0 < k) (b : ℝ)
    (hb : b < ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k)) :
    ∀ᶠ n : ℕ in atTop, b <
      (∫ ω, (hammersleyPoissonCount (Z ω) ((n : ℝ) + 1) ((n : ℝ) + 1) : ℝ) ∂P) /
        ((n : ℝ) + 1) := by
  classical
  let S : ℝ := ∑ i : Fin k, 1 / Real.sqrt (((i : ℝ) + 1) * k)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hSrange : S = ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k) := by
    dsimp [S]
    simpa using (Fin.sum_univ_eq_sum_range
      (fun i : ℕ => 1 / Real.sqrt (((i : ℝ) + 1) * k)) k)
  have hbS : b < S := by rwa [hSrange]
  have hS : 0 < S := by
    dsimp only [S]
    apply Finset.sum_pos
    · intro i _
      exact one_div_pos.mpr (Real.sqrt_pos.2 (by positivity))
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let θ := (max b 0 + S) / (2 * S)
  have hmax : max b 0 < S := max_lt hbS hS
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    apply (div_lt_one (by positivity : 0 < 2 * S)).2
    linarith
  have hθS : θ * S = (max b 0 + S) / 2 := by dsimp [θ]; field_simp
  have hbθ : b < θ * S := by rw [hθS]; have := le_max_left b (0 : ℝ); linarith
  let l (i : Fin k) : ℝ := (i : ℝ) / k
  let u (i : Fin k) : ℝ := ((i : ℝ) + 1) / k
  let γ (i : Fin k) : ℝ := θ / Real.sqrt (u i)
  have hl (i : Fin k) : 0 ≤ l i := div_nonneg (by positivity) hkR.le
  have hlu (i : Fin k) : l i ≤ u i := by
    apply div_le_div_of_nonneg_right _ hkR.le
    linarith
  have hu (i : Fin k) : u i ≤ 1 := by
    apply (div_le_one hkR).2
    have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    exact hi
  have hu0 (i : Fin k) : 0 < u i := div_pos (by positivity) hkR
  have hγ (i : Fin k) : 0 < γ i := (nearCharacteristic_rate (u i) θ (hu0 i) hθ hθ1).1
  have hchar (i : Fin k) : u i < 1 / (γ i * γ i) :=
    (nearCharacteristic_rate (u i) θ (hu0 i) hθ hθ1).2
  have hsep (i j : Fin k) (hij : i ≠ j) : u i ≤ l j ∨ u j ≤ l i := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · left
      apply div_le_div_of_nonneg_right _ hkR.le
      have hnat : i.val + 1 ≤ j.val := Nat.succ_le_iff.mpr hij
      exact_mod_cast hnat
    · right
      apply div_le_div_of_nonneg_right _ hkR.le
      have hnat : j.val + 1 ≤ i.val := Nat.succ_le_iff.mpr hji
      exact_mod_cast hnat
  have hcontrib (i : Fin k) : γ i * (u i - l i) = θ * (1 / Real.sqrt (((i : ℝ) + 1) * k)) := by
    have hdiff : u i - l i = 1 / k := by dsimp [u, l]; ring
    rw [hdiff]
    exact nearCharacteristic_contribution ((i : ℝ) + 1) k θ (by positivity) hkR
  have hsum : (∑ i, γ i * (u i - l i)) = θ * S := by
    simp only [hcontrib, ← Finset.mul_sum, S]
  have hpositive : 0 < ∑ i, γ i * (u i - l i) := by rw [hsum]; positivity
  apply hZ.eventually_partition_lower_mean_integer γ l u hγ hl hlu hu hchar hsep hpositive b
  rwa [hsum]

end ParetoPeeling
