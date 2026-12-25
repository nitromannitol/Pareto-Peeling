import ParetoPeeling.Steps.Sec3.HammersleyChronologicalEvents
import ParetoPeeling.Steps.Sec3.HammersleyUniformCloud

/-! # Chronological updates and marked clouds

The ordinary update points in the chronological event list agree with the
marked point cloud restricted to the positive time-location box.
-/

open Set
namespace ParetoPeeling

/-- A diffuse time coordinate makes the marked point sequence injective. -/
theorem hammersleyMarkedPoint_injective_of_times (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) (ht : Function.Injective times) :
    Function.Injective (fun i => hammersleyMarkedPoint (times i, events i)) := by
  intro i j hij
  apply ht
  have h := congrArg (fun z : Plane => z 0) hij
  simpa only [hammersleyMarkedPoint, pt_zero] using h

/-- The planar update points in the chronological list are exactly the
sampled marked points in the positive time-location box. -/
theorem hammersleyChronologicalEvents_updatePoints (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) (T L : ℝ) (ht : Function.Injective times)
    (htime : ∀ i < n, times i ∈ Ioc 0 T)
    (hloc : ∀ i < n, (events i).1 = true → (events i).2 ∈ Ioc 0 L) :
    {z | z ∈ hammersleyTimedUpdatePoints (hammersleyChronologicalEvents n times events)} =
      PoissonConstruction.points (n, fun i => hammersleyMarkedPoint (times i, events i)) ∩
        planarCoordinateSet (Ioc 0 T) (Ioc 0 L) := by
  have hdist : (n, fun i => hammersleyMarkedPoint (times i, events i)) ∈ PoissonConstruction.distinct := by
    intro i j hij h
    exact hij (hammersleyMarkedPoint_injective_of_times times events ht h)
  rw [PoissonConstruction.points, if_pos hdist]
  ext z
  simp only [mem_setOf_eq, hammersleyTimedUpdatePoints, List.mem_map, List.mem_filter,
    mem_inter_iff, mem_image, mem_Iio, planarCoordinateSet, mem_Ioc]
  constructor
  · rintro ⟨q, ⟨hevent, hb⟩, hz⟩
    rw [mem_hammersleyChronologicalEvents] at hevent
    obtain ⟨i, hi⟩ := hevent
    subst q
    subst z
    have hb' : (events i).1 = true := hb
    refine ⟨⟨i, i.isLt, ?_⟩, ?_⟩
    · simp [hammersleyMarkedPoint, hb']
    · simpa only [pt_zero, pt_one] using
        ⟨htime i i.isLt, hloc i i.isLt hb'⟩
  · rintro ⟨⟨i, hi, rfl⟩, htimebox, hlocbox⟩
    have hb : (events i).1 = true := by
      cases h : (events i).1 with
      | false =>
        have : (0 : ℝ) < -1 := by simpa [hammersleyMarkedPoint, h] using hlocbox.1
        linarith
      | true => rfl
    refine ⟨(times i, events i), ?_, ?_⟩
    · exact ⟨(mem_hammersleyChronologicalEvents n times events _).2 ⟨⟨i, hi⟩, rfl⟩, hb⟩
    · simp [hammersleyMarkedPoint, hb]

end ParetoPeeling
