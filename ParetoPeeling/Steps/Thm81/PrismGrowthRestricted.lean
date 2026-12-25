import ParetoPeeling.Steps.Thm81.PrismGrowthSimultaneous
import ParetoPeeling.Steps.Thm81.PoissonRestrict

/-! Simultaneous prism growth inside one Poisson cloud. -/

open Set Filter MeasureTheory ProbabilityTheory

namespace ParetoPeeling.HigherDim

/-- Restricting one Poisson cloud to a countable family of measurable
prism-containing subdomains gives simultaneous baseline growth. -/
theorem poisson_ae_countable_restricted_prism_baseline {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (S : ι → Set (Space d))
    (a : ι → Space d) (δ R : ι → ℝ)
    (hδ : ∀ t, 0 < δ t) (hδ1 : ∀ t, δ t ≤ 1) (hR : ∀ t, 0 < R t)
    (hS : ∀ t, MeasurableSet (S t)) (hSU : ∀ t, S t ⊆ U)
    (hbox : ∀ t (z : Space d), (∀ k, |z k| < R t) →
      a t + prismLinear i j (δ t) z ∈ S t)
    (hX : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ t, ∀ᶠ n in atTop, ∀ k : ℕ,
      (X n ω).Finite →
      (∀ z ∈ X n ω ∩ S t, (k : ℝ) ≤ heightReal linfNorm (X n ω) z) →
      ∀ x : Space d, (∀ l, |x l| ≤ R t / 256) →
        ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) +
          c * R t * (δ t) ^ (1 / (d : ℝ)) ≤
          rescaledHeight linfNorm n (X n ω) (a t + prismLinear i j (δ t) x) := by
  have hY : ∀ t, ∀ᶠ n in atTop, IsPoissonPointProcess P
      (fun ω => X n ω ∩ S t) (poissonIntensity (S t) n) := by
    intro t
    filter_upwards [hX] with n hn
    exact poisson_process_restrict_domain hn (hS t) (hSU t)
  obtain ⟨c, hc, he⟩ := poisson_ae_countable_prism_baseline i j hji
    (fun t n ω => X n ω ∩ S t) S a δ R hδ hδ1 hR hbox hY
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with ω hω t
  filter_upwards [hω t] with n hn k hfin hlevel x hx
  exact hn (X n ω) k hfin inter_subset_left hlevel x hx

end ParetoPeeling.HigherDim
