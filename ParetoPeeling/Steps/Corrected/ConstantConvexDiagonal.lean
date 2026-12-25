import ParetoPeeling.Infra.HalfRelaxed

/-! # Diagonalizing moving-vertex estimates -/

open Filter Set
open scoped Topology

namespace ParetoPeeling

/-- A bound valid eventually along every sequence converging to a point is
valid eventually in the product of the time and spatial neighborhood filters. -/
theorem eventually_prod_of_convergent_sequences {u : ℕ → Plane → ℝ} {x : Plane} {b : ℝ}
    (h : ∀ y : ℕ → Plane, Tendsto y atTop (𝓝 x) → ∀ᶠ n in atTop, u n (y n) < b) :
    ∀ᶠ q : ℕ × Plane in atTop ×ˢ 𝓝 x, u q.1 q.2 < b := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ q : ℕ × Plane in atTop ×ˢ 𝓝 x, b ≤ u q.1 q.2 := by
    change ¬ ∀ᶠ q : ℕ × Plane in atTop ×ˢ 𝓝 x, ¬ b ≤ u q.1 q.2
    simpa only [not_le] using hnot
  obtain ⟨s, hs, hbad⟩ := Filter.exists_seq_forall_of_frequently hfreq
  obtain ⟨θ, hθ, hmono⟩ := strictMono_subseq_of_tendsto_atTop (Filter.tendsto_prod_iff'.1 hs).1
  let N : ℕ → ℕ := fun k => (s (θ k)).1
  let z : ℕ → Plane := fun k => (s (θ k)).2
  have hN : StrictMono N := hmono
  have hz : Tendsto z atTop (𝓝 x) := (Filter.tendsto_prod_iff'.1 hs).2.comp hθ.tendsto_atTop
  let y : ℕ → Plane := fun n => if h : ∃ k, N k = n then z (Classical.choose h) else x
  have hy : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_def]
    intro S hS
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hz.eventually hS)
    apply eventually_atTop.2
    refine ⟨N K, fun n hn => ?_⟩
    by_cases hmem : ∃ k, N k = n
    · have hk : K ≤ Classical.choose hmem := hN.le_iff_le.mp (by rw [Classical.choose_spec hmem]; exact hn)
      dsimp only [y]
      rw [dif_pos hmem]
      exact hK _ hk
    · simpa [y, hmem] using mem_of_mem_nhds hS
  have heq (k : ℕ) : y (N k) = z k := by
    have hmem : ∃ j, N j = N k := ⟨k, rfl⟩
    have hk : Classical.choose hmem = k := hN.injective (Classical.choose_spec hmem)
    simp [y, hmem, hk]
  have he := hN.tendsto_atTop.eventually (h y hy)
  obtain ⟨k, hk⟩ := he.exists
  rw [heq] at hk
  exact (not_lt_of_ge (hbad (θ k))) hk

end ParetoPeeling
