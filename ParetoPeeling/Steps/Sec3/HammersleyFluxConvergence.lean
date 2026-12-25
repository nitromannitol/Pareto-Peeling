import ParetoPeeling.Steps.Sec3.PoissonCountVariance

/-! # Convergence of Hammersley fluxes

The signed flux is a difference of particle and sink counts. Convergence in
measure is stable under these additions and subtractions without independence.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
namespace ParetoPeeling

/-- The sum of two real random variables converging in measure to constants
also converges in measure to the sum, without an independence assumption. -/
theorem tendstoInMeasure_add_const {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (l : Filter ι)
    (f g : ι → Ω → ℝ) (a b : ℝ)
    (hf : TendstoInMeasure P f l (fun _ => a))
    (hg : TendstoInMeasure P g l (fun _ => b)) :
    TendstoInMeasure P (fun i ω => f i ω + g i ω) l (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hf' := hf (ε / 2) hε2
  have hg' := hg (ε / 2) hε2
  have hsum : Tendsto (fun i =>
      P.real {ω | ε / 2 ≤ ‖f i ω - a‖} + P.real {ω | ε / 2 ≤ ‖g i ω - b‖}) l (𝓝 0) := by
    simpa only [zero_add] using hf'.add hg'
  apply squeeze_zero' (Eventually.of_forall fun i => measureReal_nonneg) ?_ hsum
  apply Eventually.of_forall
  intro i
  let A := {ω | ε / 2 ≤ ‖f i ω - a‖}
  let B := {ω | ε / 2 ≤ ‖g i ω - b‖}
  have hsub : {ω | ε ≤ ‖f i ω + g i ω - (a + b)‖} ⊆ A ∪ B := by
    intro ω hω
    by_contra h
    have ha : ‖f i ω - a‖ < ε / 2 := by
      have : ω ∉ A := fun hA => h (Or.inl hA)
      exact lt_of_not_ge this
    have hb : ‖g i ω - b‖ < ε / 2 := by
      have : ω ∉ B := fun hB => h (Or.inr hB)
      exact lt_of_not_ge this
    have htri := norm_add_le (f i ω - a) (g i ω - b)
    have heq : f i ω + g i ω - (a + b) = (f i ω - a) + (g i ω - b) := by ring
    change ε ≤ ‖f i ω + g i ω - (a + b)‖ at hω
    rw [heq] at hω
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le A B)

/-- The difference of two real random variables converging in measure to
constants converges in measure to their difference. -/
theorem tendstoInMeasure_sub_const {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (l : Filter ι)
    (f g : ι → Ω → ℝ) (a b : ℝ)
    (hf : TendstoInMeasure P f l (fun _ => a))
    (hg : TendstoInMeasure P g l (fun _ => b)) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun _ => a - b) := by
  have hneg : TendstoInMeasure P (fun i ω => -g i ω) l (fun _ => -b) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hg ⊢
    intro ε hε
    simpa only [neg_sub_neg, norm_sub_rev] using hg ε hε
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add_const P l f (fun i ω => -g i ω) a (-b) hf hneg

/-- If the two particle counts and the two sink counts have their stationary
Poisson marginals, their signed normalized flux converges to the difference
of the corresponding intensities. No independence between the counts is
needed. -/
theorem poisson_stationary_flux_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ δ x : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 ≤ x)
    (Nγ Nδ Sγ Sδ : ℝ → Ω → ℕ)
    (hNγ : ∀ t, Measurable (Nγ t)) (hNδ : ∀ t, Measurable (Nδ t))
    (hSγ : ∀ t, Measurable (Sγ t)) (hSδ : ∀ t, Measurable (Sδ t))
    (hlawNγ : ∀ t (ht : 0 < t), P.map (Nγ t) =
      poissonMeasure ⟨(γ * x) * t, mul_nonneg (mul_nonneg hγ.le hx) ht.le⟩)
    (hlawNδ : ∀ t (ht : 0 < t), P.map (Nδ t) =
      poissonMeasure ⟨(δ * x) * t, mul_nonneg (mul_nonneg hδ.le hx) ht.le⟩)
    (hlawSγ : ∀ t (ht : 0 < t), P.map (Sγ t) =
      poissonMeasure ⟨(1 / γ) * t, mul_nonneg (one_div_nonneg.mpr hγ.le) ht.le⟩)
    (hlawSδ : ∀ t (ht : 0 < t), P.map (Sδ t) =
      poissonMeasure ⟨(1 / δ) * t, mul_nonneg (one_div_nonneg.mpr hδ.le) ht.le⟩) :
    TendstoInMeasure P (fun t ω =>
      ((Nδ t ω : ℝ) / t + (Sδ t ω : ℝ) / t) -
        ((Nγ t ω : ℝ) / t + (Sγ t ω : ℝ) / t)) atTop
      (fun _ => (δ * x + 1 / δ) - (γ * x + 1 / γ)) := by
  have hnγ := poisson_normalized_tendstoInMeasure P Nγ (γ * x) (mul_nonneg hγ.le hx) hNγ hlawNγ
  have hnδ := poisson_normalized_tendstoInMeasure P Nδ (δ * x) (mul_nonneg hδ.le hx) hNδ hlawNδ
  have hsγ := poisson_normalized_tendstoInMeasure P Sγ (1 / γ) (one_div_nonneg.mpr hγ.le) hSγ hlawSγ
  have hsδ := poisson_normalized_tendstoInMeasure P Sδ (1 / δ) (one_div_nonneg.mpr hδ.le) hSδ hlawSδ
  have hδ' := tendstoInMeasure_add_const P atTop _ _ (δ * x) (1 / δ) hnδ hsδ
  have hγ' := tendstoInMeasure_add_const P atTop _ _ (γ * x) (1 / γ) hnγ hsγ
  exact tendstoInMeasure_sub_const P atTop _ _ _ _ hδ' hγ'

/-- Vanishing probabilities of crossing any lower or upper linear barrier
imply convergence in measure of the normalized trajectory. -/
theorem tendstoInMeasure_velocity_of_linear_barriers {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℝ → Ω → ℝ) (v : ℝ)
    (hlower : ∀ a < v, Tendsto (fun t : ℝ => P.real {ω | d t ω ≤ a * t}) atTop (𝓝 0))
    (hupper : ∀ b > v, Tendsto (fun t : ℝ => P.real {ω | b * t < d t ω}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun t ω => d t ω / t) atTop (fun _ => v) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let a := v - ε / 2
  let b := v + ε / 2
  have ha : a < v := by dsimp [a]; linarith
  have hb : v < b := by dsimp [b]; linarith
  have hsum : Tendsto (fun t : ℝ =>
      P.real {ω | d t ω ≤ a * t} + P.real {ω | b * t < d t ω}) atTop (𝓝 0) := by
    simpa only [zero_add] using (hlower a ha).add (hupper b hb)
  apply squeeze_zero' (Eventually.of_forall fun t => measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let A := {ω | d t ω ≤ a * t}
  let B := {ω | b * t < d t ω}
  have hsub : {ω | ε ≤ ‖d t ω / t - v‖} ⊆ A ∪ B := by
    intro ω hω
    by_contra h
    have hlo : a * t < d t ω := lt_of_not_ge (fun hA => h (Or.inl hA))
    have hhi : d t ω ≤ b * t := le_of_not_gt (fun hB => h (Or.inr hB))
    have hlo' : a < d t ω / t := (lt_div_iff₀ ht).2 hlo
    have hhi' : d t ω / t ≤ b := (div_le_iff₀ ht).2 hhi
    change ε ≤ ‖d t ω / t - v‖ at hω
    rw [Real.norm_eq_abs] at hω
    have hclose : |d t ω / t - v| < ε := by
      rw [abs_lt]
      dsimp [a, b] at hlo' hhi'
      constructor <;> linarith
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le A B)

/-- If random variables converge in measure to a negative constant, the
probability that they are nonnegative tends to zero. -/
theorem tendsto_measureReal_nonneg_of_tendstoInMeasure_neg
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (l : Filter ι) (f : ι → Ω → ℝ) (c : ℝ) (hc : c < 0)
    (hf : TendstoInMeasure P f l (fun _ => c)) :
    Tendsto (fun i => P.real {ω | 0 ≤ f i ω}) l (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf
  have hlimit := hf (-c) (neg_pos.mpr hc)
  apply squeeze_zero' (Eventually.of_forall fun i => measureReal_nonneg) ?_ hlimit
  apply Eventually.of_forall
  intro i
  apply measureReal_mono ?_ (measure_ne_top P _)
  intro ω hω
  change 0 ≤ f i ω at hω
  change -c ≤ ‖f i ω - c‖
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ f i ω - c)]
  linarith

/-- If random variables converge in measure to a positive constant, the
probability that they are nonpositive tends to zero. -/
theorem tendsto_measureReal_nonpos_of_tendstoInMeasure_pos
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (l : Filter ι) (f : ι → Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : TendstoInMeasure P f l (fun _ => c)) :
    Tendsto (fun i => P.real {ω | f i ω ≤ 0}) l (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf
  have hlimit := hf c hc
  apply squeeze_zero' (Eventually.of_forall fun i => measureReal_nonneg) ?_ hlimit
  apply Eventually.of_forall
  intro i
  apply measureReal_mono ?_ (measure_ne_top P _)
  intro ω hω
  change f i ω ≤ 0 at hω
  change c ≤ ‖f i ω - c‖
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : f i ω - c ≤ 0)]
  linarith

/-- Signed flux limits and their ordering implications determine the
normalized discrepancy velocity in measure. -/
theorem tendstoInMeasure_velocity_of_flux_signs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℝ → Ω → ℝ) (v : ℝ)
    (F : ℝ → ℝ → Ω → ℝ) (limit : ℝ → ℝ)
    (hF : ∀ a, TendstoInMeasure P (F a) atTop (fun _ => limit a))
    (hneg : ∀ a < v, limit a < 0) (hpos : ∀ b > v, 0 < limit b)
    (hlo : ∀ a < v, ∀ t > 0, ∀ ω, d t ω ≤ a * t → 0 ≤ F a t ω)
    (hhi : ∀ b > v, ∀ t > 0, ∀ ω, b * t < d t ω → F b t ω ≤ 0) :
    TendstoInMeasure P (fun t ω => d t ω / t) atTop (fun _ => v) := by
  apply tendstoInMeasure_velocity_of_linear_barriers P d v
  · intro a ha
    have h := tendsto_measureReal_nonneg_of_tendstoInMeasure_neg P atTop (F a) (limit a)
      (hneg a ha) (hF a)
    apply squeeze_zero' (Eventually.of_forall fun t => measureReal_nonneg) ?_ h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply measureReal_mono ?_ (measure_ne_top P _)
    intro ω hω
    exact hlo a ha t ht ω hω
  · intro b hb
    have h := tendsto_measureReal_nonpos_of_tendstoInMeasure_pos P atTop (F b) (limit b)
      (hpos b hb) (hF b)
    apply squeeze_zero' (Eventually.of_forall fun t => measureReal_nonneg) ?_ h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply measureReal_mono ?_ (measure_ne_top P _)
    intro ω hω
    exact hhi b hb t ht ω hω

end ParetoPeeling
