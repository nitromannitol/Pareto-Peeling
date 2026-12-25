import ParetoPeeling.Steps.Sec3.HammersleyStationaryIterations
import ParetoPeeling.Steps.Sec3.HammersleySinkEvolution

/-! # Event-data and sink-evolution correspondence

Chronological event data describe the same finite particle evolution as the
update-and-sink event list.
-/

namespace ParetoPeeling

/-- Interpret a flag and location as an update or a sink event. -/
noncomputable def hammersleyEventOfData (e : Bool × ℝ) : HammersleySinkEvent ℝ :=
  if e.1 then .update e.2 else .sink

/-- Evolve a finite configuration through chronological event data. -/
noncomputable def hammersleyConfigurationEvolve (A : FinitePointConfiguration ℝ)
    (events : List (Bool × ℝ)) : FinitePointConfiguration ℝ :=
  events.foldl (fun A e => hammersleyEventStep (A, e)) A

/-- One event step agrees with the corresponding finite-set event. -/
theorem hammersleyEventStep_points (A : FinitePointConfiguration ℝ) (e : Bool × ℝ) :
    (hammersleyEventStep (A, e)).points = (hammersleyEventOfData e).apply A.points := by
  cases e with
  | mk b x =>
    cases b <;> rfl

/-- Evolution through event data agrees with update-and-sink evolution. -/
theorem hammersleyConfigurationEvolve_points (A : FinitePointConfiguration ℝ) (events : List (Bool × ℝ)) :
    (hammersleyConfigurationEvolve A events).points =
      hammersleySinkEvolve A.points (events.map hammersleyEventOfData) := by
  induction events generalizing A with
  | nil => rfl
  | cons e es ih =>
    simp only [hammersleyConfigurationEvolve, List.foldl_cons, List.map_cons,
      hammersleySinkEvolve] at ih ⊢
    rw [← (hammersleyEventStep_points A e)]
    exact ih (hammersleyEventStep (A, e))

end ParetoPeeling
