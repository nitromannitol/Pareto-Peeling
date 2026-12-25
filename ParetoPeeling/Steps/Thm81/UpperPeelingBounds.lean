import ParetoPeeling.Steps.Thm81.PeelConeChain
import ParetoPeeling.Steps.Thm81.OrthantLinear
import ParetoPeeling.Steps.Thm81.UpperHalfRelaxed

/-! Upper bounds for peeling heights and upper half-relaxed limits. -/

open Set Filter Topology Metric

namespace ParetoPeeling.HigherDim

/-- Every finite peeling height is bounded by the longest signed-cone chain
in the entire cloud, uniformly in the query point. -/
theorem heightReal_le_coneLongestChain {d : ℕ} (i : Fin d) (s : Bool)
    {A : Set (Space d)} (hA : A.Finite) (x : Space d) :
    heightReal linfNorm A x ≤ ((coneLongestChain (linfCone i s) A).toNat : ℝ) := by
  let B : Set (Space d) := {z | z ∈ A ∧ z - x ∈ linfCone i s}
  have hBA : B ⊆ A := fun _ hz => hz.1
  have htop : coneLongestChain (linfCone i s) A ≠ ⊤ := by
    rw [coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_ne_top_of_finite _ _ hA
  have hm : coneLongestChain (linfCone i s) B ≤ coneLongestChain (linfCone i s) A := by
    rw [coneLongestChain_eq_chainHeight, coneLongestChain_eq_chainHeight]
    exact Set.chainHeight_mono _ _ _ hBA
  have hp := height_toNat_le_add_coneLongestChain i s hA x 0
  have hp' : (height linfNorm A x).toNat ≤ (coneLongestChain (linfCone i s) A).toNat :=
    (by simpa [B] using hp : (height linfNorm A x).toNat ≤
      (coneLongestChain (linfCone i s) B).toNat) |>.trans (ENat.toNat_le_toNat hm htop)
  change ((height linfNorm A x).toNat : ℝ) ≤ _
  exact_mod_cast hp'

/-- One fixed order embedding bounds all finite peeling heights by an
orthant chain height. -/
theorem heightReal_le_orthant_chainHeight {d : ℕ} (i : Fin d) (s : Bool)
    {A : Set (Space d)} (hA : A.Finite) (x : Space d) :
    heightReal linfNorm A x ≤
      (((signedConeOrthantMap i s '' A).chainHeight (· ≤ ·)).toNat : ℝ) := by
  have htop : (signedConeOrthantMap i s '' A).chainHeight (· ≤ ·) ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite _ _ (hA.image _)
  have hm := ENat.toNat_le_toNat (coneLongestChain_le_orthant_chainHeight i s A) htop
  exact (heightReal_le_coneLongestChain i s hA x).trans (by exact_mod_cast hm)

/-- Eventual uniform upper bounds on a neighborhood pass to the upper
half-relaxed limit. -/
theorem upperHalfRelaxedLimit_le_of_eventually_on_nhds {d : ℕ}
    (u : ℕ → Space d → ℝ) {x : Space d} {c : ℝ} {W : Set (Space d)}
    (hW : W ∈ 𝓝 x) (hu : ∀ᶠ n in atTop, ∀ y ∈ W, u n y ≤ c) :
    upperHalfRelaxedLimit u x ≤ (c : EReal) := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu
  let δ : ℝ := min r (((N : ℝ) + 1)⁻¹)
  have hδ : 0 < δ := lt_min hr (by positivity)
  apply (upperHalfRelaxedLimit_le_relaxedSup hδ).trans
  refine iSup₂_le fun n hn => iSup₂_le fun y hy => ?_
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

/-- A uniform eventual bound on the original sequence bounds the upper
half-relaxed limit at every point. -/
theorem upperHalfRelaxedLimit_le_of_eventually_uniform {d : ℕ}
    (u : ℕ → Space d → ℝ) {c : ℝ}
    (hu : ∀ᶠ n in atTop, ∀ x, u n x ≤ c) (x : Space d) :
    upperHalfRelaxedLimit u x ≤ (c : EReal) := by
  apply upperHalfRelaxedLimit_le_of_eventually_on_nhds u (W := univ) univ_mem
  filter_upwards [hu] with n hn y _
  exact hn y

/-- An eventual bound for one embedded orthant chain bounds the upper
half-relaxed peeling limit uniformly in the query point. -/
theorem upperPeelingLimit_le_of_eventually_orthant_bound {d : ℕ}
    (i : Fin d) (s : Bool) (A : ℕ → Set (Space d)) {C : ℝ}
    (hA : ∀ᶠ n in atTop, (A n).Finite ∧
      (n : ℝ) ^ (-(1 / (d : ℝ))) *
        (((signedConeOrthantMap i s '' A n).chainHeight (· ≤ ·)).toNat : ℝ) ≤ C)
    (x : Space d) :
    upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (A n)) x ≤ (C : EReal) := by
  apply upperHalfRelaxedLimit_le_of_eventually_uniform
  filter_upwards [hA] with n hn y
  have hscale : 0 ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact (mul_le_mul_of_nonneg_left (heightReal_le_orthant_chainHeight i s hn.1 y) hscale).trans hn.2

/-- Arbitrarily small eventual local upper bounds force the upper
half-relaxed limit to be nonpositive. -/
theorem upperHalfRelaxedLimit_le_zero_of_eventually_local_small {d : ℕ}
    (u : ℕ → Space d → ℝ) (x : Space d)
    (hu : ∀ ε > 0, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ Metric.ball x r, u n y ≤ ε) :
    upperHalfRelaxedLimit u x ≤ 0 := by
  by_contra hn
  have hp : (0 : EReal) < upperHalfRelaxedLimit u x := lt_of_not_ge hn
  obtain ⟨ε, hε, hlt⟩ := EReal.exists_between_coe_real hp
  have hε' : 0 < ε := EReal.coe_lt_coe_iff.mp (by simpa using hε)
  obtain ⟨r, hr, hb⟩ := hu ε hε'
  have hle := upperHalfRelaxedLimit_le_of_eventually_on_nhds u
    (Metric.ball_mem_nhds x hr) hb
  exact (not_le_of_gt hlt) hle

end ParetoPeeling.HigherDim
