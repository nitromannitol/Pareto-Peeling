import ParetoPeeling.Steps.Thm81.ActiveConeChainGrowth
import ParetoPeeling.Steps.Thm81.ActiveConeWitnessNeighborhood

/-! Rescaled peeling growth along an active cone chain. -/

open Set Filter
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- A chain gains one rescaled peel level at each link, up to the common
height of its witnesses in the other cones. -/
theorem rescaledHeight_ge_of_active_cone_chain {d : ℕ}
    (active : Fin d × Bool) {n : ℕ} (hn : 0 < n)
    {A : Set (Space d)} (hA : A.Finite) (z : ℕ → Space d) (k cap m : ℕ)
    (hbase : (n : ℝ) ^ (-(1 / (d : ℝ))) * k ≤
      rescaledHeight linfNorm n A (z m))
    (hchain : ∀ t < m, z (t + 1) ∈ A ∧
      z (t + 1) - z t ∈ strictCone active.1 active.2)
    (hwitness : ∀ t < m, ∀ ks : Fin d × Bool, ks ≠ active →
      ∃ w ∈ A, (n : ℝ) ^ (-(1 / (d : ℝ))) * cap ≤
        rescaledHeight linfNorm n A w ∧ w - z t ∈ strictCone ks.1 ks.2) :
    min ((n : ℝ) ^ (-(1 / (d : ℝ))) * (k + m))
      ((n : ℝ) ^ (-(1 / (d : ℝ))) * cap) ≤ rescaledHeight linfNorm n A (z 0) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos hn' _
  have hb : (k : ℝ) ≤ heightReal linfNorm A (z m) := by
    rw [rescaledHeight] at hbase
    nlinarith
  have hw : ∀ t < m, ∀ ks : Fin d × Bool, ks ≠ active →
      ∃ w ∈ A, (cap : ℝ) ≤ heightReal linfNorm A w ∧
        w - z t ∈ strictCone ks.1 ks.2 := by
    intro t ht ks hks
    obtain ⟨w, hwA, hwlevel, hwcone⟩ := hwitness t ht ks hks
    refine ⟨w, hwA, ?_, hwcone⟩
    rw [rescaledHeight] at hwlevel
    nlinarith
  have hh := heightReal_ge_of_active_cone_chain active hA z k cap m hb hchain hw
  have hm := mul_le_mul_of_nonneg_left hh hs.le
  rw [← mul_min_of_nonneg _ _ hs.le]
  simpa only [rescaledHeight, Nat.cast_min, Nat.cast_add] using hm

/-- A lower test with a unique active cone yields a neighborhood in which
all active-cone chains gain height up to a fixed positive margin. -/
theorem eventually_rescaled_active_cone_chain_growth {d : ℕ}
    (active : Fin d × Bool) (X : ℕ → Set (Space d)) {U W K : Set (Space d)}
    (hW : IsOpen W) (hWU : W ⊆ U) (hWK : W ⊆ K) (hK : IsCompact K)
    {ψ v : Space d → ℝ} {x : Space d} (hxW : x ∈ W)
    (hψ : DifferentiableAt ℝ ψ x) (hcont : Continuous ψ)
    (hv : ∀ y ∈ K, (v y : EReal) = lowerHalfRelaxedLimit
      (fun n => rescaledHeight linfNorm n (X n)) y)
    (htest : ∀ y ∈ K, ψ y ≤ v y)
    (hunique : ∀ ks : Fin d × Bool, ks ≠ active →
      ¬ ∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x, q⟫_ℝ ≤ 0)
    (hocc : ∀ B : Set (Space d), IsOpen B → B.Nonempty → B ⊆ U →
      ∀ᶠ n in atTop, (X n ∩ B).Nonempty)
    (hfin : ∀ᶠ n in atTop, (X n).Finite) :
    ∃ (ρ : ℝ) (N : Set (Space d)), 0 < ρ ∧ IsOpen N ∧ x ∈ N ∧
      ∀ᶠ (n : ℕ) in atTop, ∀ (z : ℕ → Space d) (k cap m : ℕ),
        (∀ t < m, z t ∈ N) →
        (n : ℝ) ^ (-(1 / (d : ℝ))) * cap ≤ ψ x + ρ →
        (n : ℝ) ^ (-(1 / (d : ℝ))) * k ≤ rescaledHeight linfNorm n (X n) (z m) →
        (∀ t < m, z (t + 1) ∈ X n ∧
          z (t + 1) - z t ∈ strictCone active.1 active.2) →
        min ((n : ℝ) ^ (-(1 / (d : ℝ))) * (k + m))
          ((n : ℝ) ^ (-(1 / (d : ℝ))) * cap) ≤
            rescaledHeight linfNorm n (X n) (z 0) := by
  obtain ⟨ρ, N, hρ, hNo, hxN, hw⟩ :=
    eventually_high_sampled_cone_witnesses active X hW hWU hWK hK hxW hψ hcont
      hv htest hunique hocc
  refine ⟨ρ, N, hρ, hNo, hxN, ?_⟩
  filter_upwards [hw, hfin, eventually_gt_atTop 0] with n hw hn hnpos
  intro z k cap m hz hcap hbase hchain
  apply rescaledHeight_ge_of_active_cone_chain active hnpos hn z k cap m hbase hchain
  intro t ht ks hks
  obtain ⟨w, hwX, hwlevel, hwcone⟩ := hw ks hks
  exact ⟨w, hwX, hcap.trans hwlevel.le, hwcone (z t) (hz t ht)⟩

end ParetoPeeling.HigherDim
