import ParetoPeeling.Steps.Sec3.HammersleyConfigurationChronology

/-! # Chronological lists of finite planar points

A finite collection with distinct time coordinates has a unique
chronological listing, independent of its enumeration.
-/

namespace ParetoPeeling

/-- List finitely many planar points in increasing time order. -/
noncomputable def hammersleyChronologicalPointList {n : ℕ} (points : Fin n → Plane) : List Plane :=
  List.ofFn (fun i => points (Tuple.sort (fun j => (points j) 0) i))

/-- Chronological sorting preserves the collection of points. -/
theorem mem_hammersleyChronologicalPointList {n : ℕ} (points : Fin n → Plane) (z : Plane) :
    z ∈ hammersleyChronologicalPointList points ↔ ∃ i, points i = z := by
  simp only [hammersleyChronologicalPointList, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Tuple.sort (fun j => (points j) 0) i, hi⟩
  · rintro ⟨i, hi⟩
    let σ := Tuple.sort (fun j => (points j) 0)
    refine ⟨σ.symm i, ?_⟩
    change points (σ (σ.symm i)) = z
    rwa [Equiv.apply_symm_apply]

/-- Distinct time coordinates make the sorted list strictly increasing. -/
theorem pairwise_hammersleyChronologicalPointList {n : ℕ} (points : Fin n → Plane)
    (ht : Function.Injective (fun i => (points i) 0)) :
    (hammersleyChronologicalPointList points).Pairwise (fun x y => x 0 < y 0) := by
  rw [hammersleyChronologicalPointList, List.pairwise_ofFn]
  intro i j hij
  let σ := Tuple.sort (fun k => (points k) 0)
  have hle : (points (σ i)) 0 ≤ (points (σ j)) 0 :=
    Tuple.monotone_sort (fun k => (points k) 0) hij.le
  apply lt_of_le_of_ne hle
  intro he
  have : σ i = σ j := ht he
  exact hij.ne (σ.injective this)

/-- Strictly time-ordered planar lists with the same points are equal. -/
theorem eq_of_pairwise_time_of_mem_iff {xs ys : List Plane}
    (hx : xs.Pairwise (fun x y => x 0 < y 0))
    (hy : ys.Pairwise (fun x y => x 0 < y 0))
    (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  have hnx : xs.Nodup := hx.imp (fun {a b} hxy => fun he : a = b => (ne_of_lt hxy) (congrArg (fun z : Plane => z 0) he))
  have hny : ys.Nodup := hy.imp (fun {a b} hxy => fun he : a = b => (ne_of_lt hxy) (congrArg (fun z : Plane => z 0) he))
  have hp := (List.perm_ext_iff_of_nodup hnx hny).mpr hmem
  exact hp.eq_of_pairwise (fun _ _ _ _ hab hba => (lt_asymm hab hba).elim) hx hy

/-- Any two enumerations of the same time-distinct points have the same
chronological list. -/
theorem hammersleyChronologicalPointList_eq {n m : ℕ} (f : Fin n → Plane) (g : Fin m → Plane)
    (hf : Function.Injective (fun i => (f i) 0))
    (hg : Function.Injective (fun i => (g i) 0))
    (hmem : ∀ z, (∃ i, f i = z) ↔ ∃ j, g j = z) :
    hammersleyChronologicalPointList f = hammersleyChronologicalPointList g := by
  apply eq_of_pairwise_time_of_mem_iff (pairwise_hammersleyChronologicalPointList f hf)
    (pairwise_hammersleyChronologicalPointList g hg)
  intro z
  simpa only [mem_hammersleyChronologicalPointList] using hmem z

end ParetoPeeling
