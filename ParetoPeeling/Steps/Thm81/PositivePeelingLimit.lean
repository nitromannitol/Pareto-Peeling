import ParetoPeeling.Steps.Thm81.RootScaleGeometry
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed

/-! Positivity of lower half-relaxed limits from local shell growth. -/

open Set Filter MeasureTheory ProbabilityTheory Topology Metric

namespace ParetoPeeling.HigherDim

/-- Eventual uniform lower bounds on a neighborhood pass to the lower
half-relaxed limit. -/
theorem le_lowerHalfRelaxedLimit_of_eventually_on_nhds {d : ℕ}
    (u : ℕ → Space d → ℝ) {x : Space d} {c : ℝ} {W : Set (Space d)}
    (hW : W ∈ 𝓝 x) (hu : ∀ᶠ n in atTop, ∀ y ∈ W, c ≤ u n y) :
    (c : EReal) ≤ lowerHalfRelaxedLimit u x := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu
  let δ : ℝ := min r (((N : ℝ) + 1)⁻¹)
  have hδ : 0 < δ := lt_min hr (by positivity)
  apply (show (c : EReal) ≤ relaxedInf u δ x from ?_).trans
    (relaxedInf_le_lowerHalfRelaxedLimit hδ)
  refine le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_
  have hinv : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
    have := min_le_right r (((N : ℝ) + 1)⁻¹)
    have := norm_nonneg (y - x)
    dsimp [δ] at hy
    linarith
  have hnN : N ≤ n := (Nat.le_succ N).trans (ParetoPeeling.succ_le_of_inv_le hn hinv)
  have hyW : y ∈ W := hrW (by
    rw [Metric.mem_ball, dist_eq_norm]
    have := min_le_left r (((N : ℝ) + 1)⁻¹)
    have hinvpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    dsimp [δ] at hy
    linarith)
  exact EReal.coe_le_coe_iff.mpr (hN n hnN y hyW)

/-- On a fixed coordinate box in a bounded domain, the lower half-relaxed
limit is positive throughout a smaller Euclidean ball almost surely. -/
theorem poisson_ae_lowerHalfRelaxedLimit_positive_on_ball {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (a : Space d)
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U) {R : ℝ} (hR : 0 < R)
    (hU : ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U)
    (hY : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∃ q : ℝ, 0 < q ∧ ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball a q,
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Y n ω)) x := by
  obtain ⟨q, c, hq, hc, he⟩ :=
    poisson_ae_eventually_positive_on_box_of_bounded i Y a hopen hbounded hR hU hY
  refine ⟨q, hq, ?_⟩
  filter_upwards [he] with ω hω x hx
  have hn : Metric.ball a q ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have he' : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball a q,
      c ≤ rescaledHeight linfNorm n (Y n ω) y := by
    filter_upwards [hω] with n hn y hy
    apply hn y
    intro j
    have hj : |(y - a) j| ≤ ‖y - a‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - a) j
    have hy' : ‖y - a‖ < q := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact (hj.trans hy'.le)
  have hl := le_lowerHalfRelaxedLimit_of_eventually_on_nhds _ hn he'
  exact (show (0 : EReal) < (c : EReal) from EReal.coe_lt_coe_iff.mpr hc).trans_le hl

/-- Every point of an open set is the center of a coordinate box contained
in that set. -/
theorem exists_coordinate_box_subset_of_isOpen {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) {a : Space d} (ha : a ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U := by
  let f : (Fin d → ℝ) → Space d := WithLp.toLp 2
  have hf : Continuous f := PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  have ha' : WithLp.ofLp a ∈ f ⁻¹' U := by simpa [f] using ha
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp (hU.preimage hf) (WithLp.ofLp a) ha'
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hball : WithLp.ofLp z ∈ Metric.ball (WithLp.ofLp a) R := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hR]
    intro j
    simpa [Real.norm_eq_abs] using hz j
  have := hsub hball
  simpa [f] using this

/-- For bounded open domains, the lower half-relaxed limit is strictly
positive at every interior point on one probability-one event. -/
theorem poisson_ae_lowerHalfRelaxedLimit_positive {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) {U : Set (Space d)}
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U)
    (hY : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ x ∈ U,
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Y n ω)) x := by
  classical
  have hlocal : ∀ a : U, ∃ q : ℝ, 0 < q ∧ ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball a.1 q,
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Y n ω)) x := by
    intro a
    obtain ⟨R, hR, hbox⟩ := exists_coordinate_box_subset_of_isOpen hopen a.2
    exact poisson_ae_lowerHalfRelaxedLimit_positive_on_ball i Y a.1 hopen hbounded hR hbox hY
  choose q hq he using hlocal
  have hcover : U ⊆ ⋃ a : U, Metric.ball a.1 (q a) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hq ⟨x, hx⟩)⟩
  obtain ⟨S, hS, hsub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    (fun a : U => Metric.ball a.1 (q a)) (fun _ => isOpen_ball) hcover
  letI : Countable S := hS.to_subtype
  have hae : ∀ᵐ ω ∂P, ∀ a : S, ∀ x ∈ Metric.ball a.1.1 (q a.1),
      0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (Y n ω)) x :=
    ae_all_iff.mpr (fun a => he a.1)
  filter_upwards [hae] with ω hω x hx
  have hx' := hsub hx
  simp only [mem_iUnion] at hx'
  obtain ⟨a, ha, hxa⟩ := hx'
  exact hω ⟨a, ha⟩ x hxa

end ParetoPeeling.HigherDim
