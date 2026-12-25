import ParetoPeeling.Steps.Corrected.SharpnessP1Uniform

/-! # Uniform convergence from monotone local sandwiches -/

open Set Filter
open scoped Topology

namespace ParetoPeeling

/-- Pointwise convergence on a set of bracketing points implies uniform
convergence on a compact set when monotonicity sandwiches nearby values and
the limiting values of the two brackets are close. -/
theorem sharpnessP1_uniform_of_monotone_brackets
    {α : Type*} [TopologicalSpace α] {K Q : Set α} (hK : IsCompact K)
    (rel : α → α → Prop) (F : ℕ → α → ℝ) (f : α → ℝ)
    (hmono : ∀ n a b, rel a b → F n a ≤ F n b)
    (hpoint : ∀ x ∈ Q, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hbracket : ∀ x ∈ K, ∀ ε > 0, ∃ a ∈ Q, ∃ b ∈ Q, ∃ T ∈ 𝓝[K] x,
      ∀ y ∈ T, rel a y ∧ rel y b ∧ |f a - f y| < ε ∧ |f b - f y| < ε) :
    TendstoUniformlyOn F f atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨a, ha, b, hb, T, hT, hbr⟩ := hbracket x hx (ε / 3) (by positivity)
  refine ⟨T, hT, ?_⟩
  have hA := (Metric.tendsto_atTop.1 (hpoint a ha)) (ε / 3) (by positivity)
  have hB := (Metric.tendsto_atTop.1 (hpoint b hb)) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hA
  obtain ⟨M, hM⟩ := hB
  filter_upwards [eventually_ge_atTop (max N M)] with n hn y hy
  have h1 := hN n ((le_max_left N M).trans hn)
  have h2 := hM n ((le_max_right N M).trans hn)
  simp only [Real.dist_eq] at h1 h2 ⊢
  obtain ⟨hay, hyb, hfa, hfb⟩ := hbr y hy
  have hlo := hmono n a y hay
  have hhi := hmono n y b hyb
  rw [abs_lt] at h1 h2 hfa hfb ⊢
  constructor <;> linarith

end ParetoPeeling
