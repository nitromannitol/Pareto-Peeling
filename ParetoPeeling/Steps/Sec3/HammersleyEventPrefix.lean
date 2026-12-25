import ParetoPeeling.Steps.Sec3.HammersleyEventBridge

/-! # Measurable event prefixes

A finite prefix of chronological update-or-sink data evolves a configuration
measurably and agrees with finite sink evolution.
-/

open MeasureTheory ProbabilityTheory
namespace ParetoPeeling

/-- Evolve through the first `n` entries of an event sequence. -/
noncomputable def hammersleyEventPrefix (A : FinitePointConfiguration ℝ)
    (events : ℕ → Bool × ℝ) : ℕ → FinitePointConfiguration ℝ
  | 0 => A
  | n + 1 => hammersleyEventStep (hammersleyEventPrefix A events n, events n)

/-- A fixed event prefix is jointly measurable in its initial state and data. -/
theorem measurable_hammersleyEventPrefix (n : ℕ) : Measurable (fun p : FinitePointConfiguration ℝ × (ℕ → Bool × ℝ) =>
    hammersleyEventPrefix p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact measurable_hammersleyEventStep.comp
      (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- The prefix recursion agrees with chronological list evolution. -/
theorem hammersleyEventPrefix_eq_evolve (A : FinitePointConfiguration ℝ) (events : ℕ → Bool × ℝ) (n : ℕ) :
    hammersleyEventPrefix A events n =
      hammersleyConfigurationEvolve A ((List.range n).map events) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hammersleyEventPrefix, List.range_succ, List.map_append, List.map_singleton,
      hammersleyConfigurationEvolve, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]


/-- Evolution through a varying finite prefix is measurable. -/
theorem measurable_hammersleyEventPrefix_random : Measurable (fun p : ℕ × (FinitePointConfiguration ℝ × (ℕ → Bool × ℝ)) =>
    hammersleyEventPrefix p.2.1 p.2.2 p.1) := by
  apply measurable_from_prod_countable_right
  intro n
  exact measurable_hammersleyEventPrefix n

/-- The points after a prefix agree with finite update-and-sink evolution. -/
theorem hammersleyEventPrefix_points (A : FinitePointConfiguration ℝ) (events : ℕ → Bool × ℝ) (n : ℕ) :
    (hammersleyEventPrefix A events n).points =
      hammersleySinkEvolve A.points (((List.range n).map events).map hammersleyEventOfData) := by
  rw [hammersleyEventPrefix_eq_evolve, hammersleyConfigurationEvolve_points]

end ParetoPeeling
