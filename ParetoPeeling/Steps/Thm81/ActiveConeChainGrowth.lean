import ParetoPeeling.Steps.Thm81.PeelingFiniteWitness

/-! Peeling growth along a chain with high witnesses in the other cones. -/

open Set

namespace ParetoPeeling.HigherDim

/-- A strict active-cone chain gains one peel level per link, up to the
common level of the witnesses in the other signed cones. -/
theorem mem_interior_peel_of_active_cone_chain {d : ℕ}
    (active : Fin d × Bool) (A : Set (Space d)) (z : ℕ → Space d)
    (k cap m : ℕ)
    (hbase : z m ∈ interior (peel linfNorm A k))
    (hchain : ∀ t < m, z (t + 1) ∈ A ∧
      z (t + 1) - z t ∈ strictCone active.1 active.2)
    (hwitness : ∀ t < m, ∀ ks : Fin d × Bool, ks ≠ active →
      ∃ w ∈ A ∩ interior (peel linfNorm A cap), w - z t ∈ strictCone ks.1 ks.2) :
    z 0 ∈ interior (peel linfNorm A (min (k + m) cap)) := by
  induction m generalizing z with
  | zero =>
    apply interior_peel_antitone linfNorm A (min_le_left _ _)
    simpa using hbase
  | succ m ih =>
    let z' : ℕ → Space d := fun t => z (t + 1)
    have hbase' : z' m ∈ interior (peel linfNorm A k) := by simpa [z', Nat.succ_eq_add_one] using hbase
    have hchain' : ∀ t < m, z' (t + 1) ∈ A ∧
        z' (t + 1) - z' t ∈ strictCone active.1 active.2 := by
      intro t ht
      simpa [z', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchain (t + 1) (by omega)
    have hwitness' : ∀ t < m, ∀ ks : Fin d × Bool, ks ≠ active →
        ∃ w ∈ A ∩ interior (peel linfNorm A cap), w - z' t ∈ strictCone ks.1 ks.2 := by
      intro t ht ks hks
      simpa [z'] using hwitness (t + 1) (by omega) ks hks
    have hnext : z 1 ∈ interior (peel linfNorm A (min (k + m) cap)) := by
      simpa [z'] using ih z' hbase' hchain' hwitness'
    have hstep : z 0 ∈ interior (peel linfNorm A (min (k + m) cap + 1)) := by
      change z 0 ∈ interior (paretoHull linfNorm
        (A ∩ interior (peel linfNorm A (min (k + m) cap))))
      apply mem_interior_paretoHull_of_strict
      intro ks
      by_cases hks : ks = active
      · subst ks
        exact ⟨z 1, ⟨(hchain 0 (by omega)).1, hnext⟩,
          by simpa using (hchain 0 (by omega)).2⟩
      · obtain ⟨w, ⟨hwA, hwlevel⟩, hwcone⟩ := hwitness 0 (by omega) ks hks
        exact ⟨w, ⟨hwA, interior_peel_antitone linfNorm A (min_le_right _ _) hwlevel⟩, hwcone⟩
    apply interior_peel_antitone linfNorm A (show min (k + (m + 1)) cap ≤
      min (k + m) cap + 1 by omega)
    exact hstep

/-- A finite-cloud height bound implies membership of the corresponding
peel interior, including level zero. -/
theorem mem_interior_peel_of_heightReal_ge {d : ℕ} (i : Fin d)
    {A : Set (Space d)} (hA : A.Finite) {x : Space d} {k : ℕ}
    (hk : (k : ℝ) ≤ heightReal linfNorm A x) :
    x ∈ interior (peel linfNorm A k) := by
  by_cases hk0 : k = 0
  · simp [hk0, peel]
  · apply (mem_interior_peel_iff_le_height linfNorm A x (by omega)).2
    have hk' : k ≤ (height linfNorm A x).toNat := by
      change (k : ℝ) ≤ ((height linfNorm A x).toNat : ℝ) at hk
      exact_mod_cast hk
    have he : (k : ℕ∞) ≤ ((height linfNorm A x).toNat : ℕ∞) := by exact_mod_cast hk'
    simpa [ENat.coe_toNat (height_linf_ne_top i hA x)] using he

/-- A strict chain with a baseline at its endpoint increases the height at
its start, until it reaches the common height of the other cone witnesses. -/
theorem heightReal_ge_of_active_cone_chain {d : ℕ}
    (active : Fin d × Bool) {A : Set (Space d)} (hA : A.Finite)
    (z : ℕ → Space d) (k cap m : ℕ)
    (hbase : (k : ℝ) ≤ heightReal linfNorm A (z m))
    (hchain : ∀ t < m, z (t + 1) ∈ A ∧
      z (t + 1) - z t ∈ strictCone active.1 active.2)
    (hwitness : ∀ t < m, ∀ ks : Fin d × Bool, ks ≠ active →
      ∃ w ∈ A, (cap : ℝ) ≤ heightReal linfNorm A w ∧ w - z t ∈ strictCone ks.1 ks.2) :
    ((min (k + m) cap : ℕ) : ℝ) ≤ heightReal linfNorm A (z 0) := by
  have hb := mem_interior_peel_of_heightReal_ge active.1 hA hbase
  have hw : ∀ t < m, ∀ ks : Fin d × Bool, ks ≠ active →
      ∃ w ∈ A ∩ interior (peel linfNorm A cap), w - z t ∈ strictCone ks.1 ks.2 := by
    intro t ht ks hks
    obtain ⟨w, hwA, hwlevel, hwcone⟩ := hwitness t ht ks hks
    exact ⟨w, ⟨hwA, mem_interior_peel_of_heightReal_ge active.1 hA hwlevel⟩, hwcone⟩
  have hp := mem_interior_peel_of_active_cone_chain active A z k cap m hb hchain hw
  by_cases hzero : min (k + m) cap = 0
  · simp [hzero, heightReal]
  · have hh := (mem_interior_peel_iff_le_height linfNorm A (z 0) (by omega)).1 hp
    have hh' : min (k + m) cap ≤ (height linfNorm A (z 0)).toNat := by
      apply ENat.coe_le_coe.mp
      rw [ENat.coe_toNat (height_linf_ne_top active.1 hA (z 0))]
      exact hh
    change ((min (k + m) cap : ℕ) : ℝ) ≤ ((height linfNorm A (z 0)).toNat : ℝ)
    exact_mod_cast hh'

end ParetoPeeling.HigherDim
