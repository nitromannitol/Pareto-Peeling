import ParetoPeeling.Proofs.Thm81.ConeGapCover
import ParetoPeeling.Proofs.Thm81.ConeGapHalfRelaxed
import ParetoPeeling.Proofs.Thm81.ConeGapLimit
import ParetoPeeling.Proofs.Thm81.HeightBound
import ParetoPeeling.Proofs.Thm81.CompCoreHamiltonian
import ParetoPeeling.Steps.Thm81.ComparisonSteps
import ParetoPeeling.Steps.Thm81.ConeGeneratorBasis
import ParetoPeeling.Steps.Thm81.Chains
import ParetoPeeling.Steps.Thm81.DirectionalMonotonicity

/-! # Theorem 8.1, cone-gap sub-step (c): the deterministic core of the cone-gap lemma

`coneGap_of_sample`: for a fixed sample `X n` (finite clouds in `U` for `n ≥ 1`) whose rescaled
heights `u n = n^{-1/d} u_{X n}` have a real upper half-relaxed limit, if the Taylor bound holds at
smooth test functions (`ConeGapTaylorBound`) and the moving-interval upper bound holds for the sample
(`hMI`), then the upper half-relaxed limit satisfies `ConeGapUpperTest`.

The argument (the cone-gap lemma): take a recovering sequence of moving points; the
sampled points above the level `n^{1/d}(h - t)` lie in a small ball (by the gap) and in the cap
`{⟪-∇ψ, · ⟫ ≤ s}` (by the Taylor bound and sequential compactness); (T) and the finite cone cover
bound the chain length by a cone interval whose value gives the required inequality. -/

open Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- The rescaled height sequence of a sample. -/
noncomputable def coneGapU (X : ℕ → Set (Space d)) : ℕ → Space d → ℝ :=
  fun n => rescaledHeight linfNorm n (X n)

/-- The Taylor bound at smooth test functions: for `ψ` smooth at `x` with gradient strictly
negative on a closed cone `K \ {0}`, and `ε ∈ (0,1)`, there is a radius `r0` such that
`ψ z ≤ ψ y + (1 - ε) ⟪∇ψ(x), z - y⟫` for `y, z` in the ball of radius `r0` with `z - y ∈ K`. -/
def ConeGapTaylorBound (d : ℕ) : Prop :=
  ∀ (ψ : Space d → ℝ) (x : Space d), IsSmoothTestFunctionAt ψ x →
    ∀ K : Set (Space d), IsClosed K → (∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K) →
      (∀ q ∈ K, q ≠ 0 → ⟪gradient ψ x, q⟫_ℝ < 0) →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ r0 : ℝ, 0 < r0 ∧
        ∀ y ∈ Metric.closedBall x r0, ∀ z ∈ Metric.closedBall x r0, z - y ∈ K →
          ψ z ≤ ψ y + (1 - ε) * ⟪gradient ψ x, z - y⟫_ℝ

/-- The deterministic core of the cone-gap test for one sample. -/
theorem coneGap_of_sample (hd : 2 ≤ d) {g : (Fin d × Bool) → Space d → ℝ}
    (hg : HasNormalizedConeShapes g) {U : Set (Space d)} (hbd : Bornology.IsBounded U)
    (htay : ConeGapTaylorBound d) (X : ℕ → Set (Space d))
    (hfin : ∀ n : ℕ, 1 ≤ n → (X n).Finite ∧ X n ⊆ U)
    (hreal : ∀ z : Space d, ∃ c : ℝ, upperHalfRelaxedLimit (coneGapU X) z = (c : EReal))
    (hMI : ∀ (ks : Fin d × Bool) (q : Space d), q ∈ interior (linfCone ks.1 ks.2) →
      ∀ x : Space d, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ y : Space d,
        dist y x < ρ → (n : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain (linfCone ks.1 ks.2)
            (X n ∩ {w | w - y ∈ coneInterval (linfCone ks.1 ks.2) q})).toNat : ℝ) ≤
            g ks q + ε) :
    ConeGapUpperTest g U
      (fun x => (upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n)) x).toReal) := by
  intro x hxU hapos ψ hψ htouchdata ks hneg hgap
  obtain ⟨rt, hrt, htouch, hψx⟩ := htouchdata
  have hd0 : 0 < d := by omega
  have hbar : ∀ z : Space d, upperHalfRelaxedLimit (coneGapU X) z =
      (((upperHalfRelaxedLimit (coneGapU X) z).toReal : ℝ) : EReal) := by
    intro z
    obtain ⟨c, hc⟩ := hreal z
    rw [hc, EReal.toReal_coe]
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℝ, (upperHalfRelaxedLimit (coneGapU X) x).toReal = h0 := ⟨_, rfl⟩
  have hu0 : upperHalfRelaxedLimit (coneGapU X) x = (h0 : EReal) := by
    rw [hbar x, hh0]
  have hapos' : 0 < h0 := by
    rw [← hh0]
    exact hapos
  have hψx' : ψ x = h0 := by
    rw [← hh0]
    exact hψx
  have htouch' : ∀ y ∈ Metric.closedBall x rt,
      (upperHalfRelaxedLimit (coneGapU X) y).toReal ≤ ψ y := htouch
  have hgap' : ∀ r : ℝ, 0 < r → ∃ η : ℝ, η < h0 ∧ ∀ z ∈ closure U,
      z - x ∈ linfCone ks.1 ks.2 → r ≤ dist z x →
        (upperHalfRelaxedLimit (coneGapU X) z).toReal ≤ η := by
    intro r hr
    obtain ⟨η, hη, hηz⟩ := hgap r hr
    exact ⟨η, by rw [← hh0]; exact hη, hηz⟩
  -- the main claim: a finite cone cover gives the Hamiltonian inequality with any slack `ρ`
  have key : ∀ ρ : ℝ, 0 < ρ → ∃ q ∈ interior (linfCone ks.1 ks.2),
      ⟪-gradient ψ x, q⟫_ℝ ≤ (1 + ρ) * g ks q := by
    intro ρ hρ
    have hKc : IsClosed (linfCone ks.1 ks.2) := isClosed_linfCone ks.1 ks.2
    have hKs : ∀ q ∈ linfCone ks.1 ks.2, ∀ t : ℝ, 0 ≤ t → t • q ∈ linfCone ks.1 ks.2 :=
      fun q hq t ht => linfCone_smul_mem ks.1 ks.2 hq ht
    have hKa : ∀ q ∈ linfCone ks.1 ks.2, ∀ q' ∈ linfCone ks.1 ks.2,
        q + q' ∈ linfCone ks.1 ks.2 :=
      fun q hq q' hq' => linfCone_add_mem ks.1 ks.2 hq hq'
    obtain ⟨e, he⟩ := linfCone_interior_nonempty ks.1 ks.2
    have h0K : (0 : Space d) ∈ linfCone ks.1 ks.2 := by
      simpa using hKs e (interior_subset he) 0 le_rfl
    set K := linfCone ks.1 ks.2 with hKdef
    set p : Space d := -gradient ψ x with hpdef
    have hp : ∀ q ∈ K, q ≠ 0 → 0 < ⟪p, q⟫_ℝ := by
      intro q hq hq0
      rw [hpdef, inner_neg_left]
      have := hneg q hq hq0
      linarith
    set ε : ℝ := ρ / (4 + ρ) with hεdef
    have h4ne : (4 : ℝ) + ρ ≠ 0 := by positivity
    have hε0 : 0 < ε := by rw [hεdef]; positivity
    have hε1 : ε < 1 := by
      rw [hεdef, div_lt_one (by positivity)]
      linarith
    have h1ε : (1 - ε) * (1 + ρ / 4) = 1 := by
      rw [hεdef]
      field_simp
      ring
    have hψ2 := hψ
    obtain ⟨r0, hr0, hTay⟩ := htay ψ x hψ K hKc hKs hneg ε hε0 hε1
    obtain ⟨V, hVn, hψV⟩ := hψ2
    obtain ⟨δ, hδ, hballV⟩ := Metric.mem_nhds_iff.1 hVn
    have hmpos : 0 < min (min r0 rt) δ := lt_min (lt_min hr0 hrt) hδ
    obtain ⟨r, hr, hrr0, hrrt, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r0 ∧ r ≤ rt ∧ r < δ := by
      refine ⟨min (min r0 rt) δ / 2, half_pos hmpos, ?_, ?_, ?_⟩
      · have := min_le_left (min r0 rt) δ
        have := min_le_left r0 rt
        linarith
      · have := min_le_left (min r0 rt) δ
        have := min_le_right r0 rt
        linarith
      · have := min_le_right (min r0 rt) δ
        linarith
    obtain ⟨η, hηlt, hηgap⟩ := hgap' r hr
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min ((h0 - η) / 2) (h0 / 2) := ⟨_, rfl⟩
    have ht1 : t ≤ (h0 - η) / 2 := by rw [ht_def]; exact min_le_left _ _
    have ht2 : t ≤ h0 / 2 := by rw [ht_def]; exact min_le_right _ _
    have ht : 0 < t := by rw [ht_def]; exact lt_min (by linarith) (by linarith)
    have hηt : η < h0 - t := by linarith
    have hth : 0 ≤ h0 - t := by linarith
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ρ / (8 + 8 * ρ) := ⟨_, rfl⟩
    have h8ne : (8 : ℝ) + 8 * ρ ≠ 0 := by positivity
    have hσpos : 0 < σ := by rw [hσdef]; positivity
    have hσρ : σ * (8 + 8 * ρ) = ρ := by
      rw [hσdef, div_mul_cancel₀ _ h8ne]
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (t + σ * t) * (1 + ρ / 4) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hsdef]; positivity
    have hs1 : s * (1 - ε) = t + σ * t := by
      rw [hsdef]
      linear_combination (t + σ * t) * h1ε
    have harith : s + σ * t ≤ (1 + ρ) * (t - 2 * σ * t) := by
      have hid : (1 + ρ) * (t - 2 * σ * t) - ((t + σ * t) * (1 + ρ / 4) + σ * t) =
          t / 4 * σ * (8 + 15 * ρ) := by
        linear_combination (-(3 * t / 4)) * hσρ
      have hnn : 0 ≤ t / 4 * σ * (8 + 15 * ρ) := by positivity
      rw [hsdef]
      linarith
    -- the finite cover of the cap
    obtain ⟨F, hFne, hFprop, hFcov⟩ :=
      coneGap_cover hKc hKs hKa he hp hs0 (by positivity : (0 : ℝ) < σ * t)
    -- the recovering sequence of moving points
    obtain ⟨m, y, hmT, hyT, hrec⟩ := coneGap_exists_recovering (u := coneGapU X) hu0
    -- the moving-interval bounds on the finite cover, eventually in the recovering index
    have hMIev : ∀ᶠ k in atTop, ∀ q' ∈ F,
        ((m k : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain K (X (m k) ∩ {w | w - y k ∈ coneInterval K q'})).toNat : ℝ) ≤
          g ks q' + σ * t := by
      rw [Filter.eventually_all_finset]
      intro q' hq'
      obtain ⟨ρq, hρq, hev⟩ := hMI ks q' (hFprop q' hq').1 x (σ * t) (by positivity)
      filter_upwards [hmT.eventually hev, hyT.eventually (Metric.ball_mem_nhds x hρq)]
        with k h1 h2
      exact h1 (y k) (Metric.mem_ball.1 h2)
    -- the sampled points above the level, as a set depending on the index
    obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Space d), ∀ k, S k =
        {z : Space d | z ∈ X (m k) ∧ z - y k ∈ K ∧
          ((⌊((m k : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊ : ℕ) : ℕ∞) ≤
            height linfNorm (X (m k)) z} :=
      ⟨fun k => {z : Space d | z ∈ X (m k) ∧ z - y k ∈ K ∧
          ((⌊((m k : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊ : ℕ) : ℕ∞) ≤
            height linfNorm (X (m k)) z}, fun k => rfl⟩
    have hmemS : ∀ k z, z ∈ S k ↔ (z ∈ X (m k) ∧ z - y k ∈ K ∧
        ((⌊((m k : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊ : ℕ) : ℕ∞) ≤
          height linfNorm (X (m k)) z) := fun k z => by
      rw [hS k]
      rfl
    -- C1: the sampled points above the level lie in the small ball around `x`
    have C1 : ∀ᶠ k in atTop, ∀ z ∈ S k, z ∈ Metric.closedBall x r := by
      by_contra hcon
      have hfreq : ∃ᶠ k in atTop, ∃ z ∈ S k, z ∉ Metric.closedBall x r ∧ 1 ≤ m k := by
        refine ((Filter.not_eventually.1 hcon).and_eventually
          (hmT.eventually_ge_atTop 1)).mono ?_
        intro k hk
        obtain ⟨hk1, hk2⟩ := hk
        push Not at hk1
        obtain ⟨z, hz, hzC⟩ := hk1
        exact ⟨z, hz, hzC, hk2⟩
      obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
      choose zw hzw using hφP
      have hzU : ∀ j, zw j ∈ closure U := fun j =>
        subset_closure ((hfin (m (φ j)) (hzw j).2.2).2 ((hmemS (φ j) (zw j)).1 (hzw j).1).1)
      obtain ⟨zb, hzbU, sub1, hsub1, hlim1⟩ := hbd.isCompact_closure.tendsto_subseq hzU
      have hsubφ : StrictMono (φ ∘ sub1) := hφ.comp hsub1
      have hN : Tendsto (fun j => m (φ (sub1 j))) atTop atTop := hmT.comp hsubφ.tendsto_atTop
      have hy_sub : Tendsto (fun j => y (φ (sub1 j))) atTop (𝓝 x) :=
        hyT.comp hsubφ.tendsto_atTop
      have hfinj : ∀ j, (X (m (φ (sub1 j)))).Finite := fun j =>
        (hfin (m (φ (sub1 j))) (hzw (sub1 j)).2.2).1
      have hH : ∀ j, height linfNorm (X (m (φ (sub1 j)))) (zw (sub1 j)) ≠ ⊤ := fun j =>
        coneGap_height_ne_top hd0 (hfinj j) _
      have hS' : ∀ j, ((⌊((m (φ (sub1 j)) : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊ : ℕ) : ℕ∞) ≤
          height linfNorm (X (m (φ (sub1 j)))) (zw (sub1 j)) := fun j =>
        ((hmemS (φ (sub1 j)) (zw (sub1 j))).1 (hzw (sub1 j)).1).2.2
      have hlow : ((h0 - t : ℝ) : EReal) ≤ upperHalfRelaxedLimit (coneGapU X) zb :=
        coneGap_limit_lower hd0 hth hN hlim1 hH hS'
      have hdiffK : ∀ j, zw (sub1 j) - y (φ (sub1 j)) ∈ K := fun j =>
        ((hmemS (φ (sub1 j)) (zw (sub1 j))).1 (hzw (sub1 j)).1).2.1
      have hdiff : Tendsto (fun j => zw (sub1 j) - y (φ (sub1 j))) atTop (𝓝 (zb - x)) :=
        hlim1.sub hy_sub
      have hzbK : zb - x ∈ K := hKc.mem_of_tendsto hdiff (Eventually.of_forall hdiffK)
      have hdist : Tendsto (fun j => dist (zw (sub1 j)) x) atTop (𝓝 (dist zb x)) :=
        hlim1.dist tendsto_const_nhds
      have hrdist : r ≤ dist zb x := by
        refine ge_of_tendsto hdist (Eventually.of_forall fun j => ?_)
        have hout := (hzw (sub1 j)).2.1
        rw [Metric.mem_closedBall, not_le] at hout
        exact hout.le
      have hgz : (upperHalfRelaxedLimit (coneGapU X) zb).toReal ≤ η :=
        hηgap zb hzbU hzbK hrdist
      rw [hbar zb] at hlow
      have hlow' : h0 - t ≤ (upperHalfRelaxedLimit (coneGapU X) zb).toReal :=
        EReal.coe_le_coe_iff.1 hlow
      linarith
    -- C2: the sampled points above the level lie in the cap of level `s`
    have C2 : ∀ᶠ k in atTop, ∀ z ∈ S k, ⟪p, z - y k⟫_ℝ ≤ s := by
      by_contra hcon
      have h2 : ∃ᶠ k in atTop, ∃ z ∈ S k, s < ⟪p, z - y k⟫_ℝ := by
        refine (Filter.not_eventually.1 hcon).mono ?_
        intro k hk
        push Not at hk
        exact hk
      have h3 := h2.and_eventually (C1.and (hmT.eventually_ge_atTop 1))
      have hfreq : ∃ᶠ k in atTop, ∃ z ∈ S k, s < ⟪p, z - y k⟫_ℝ ∧
          z ∈ Metric.closedBall x r ∧ 1 ≤ m k := by
        refine h3.mono ?_
        intro k hk
        obtain ⟨⟨z, hzS, hzs⟩, hC1k, hm1⟩ := hk
        exact ⟨z, hzS, hzs, hC1k z hzS, hm1⟩
      obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfreq
      choose zw hzw using hφP
      obtain ⟨zb, hzbC, sub1, hsub1, hlim1⟩ :=
        (isCompact_closedBall x r).tendsto_subseq (fun j => (hzw j).2.2.1)
      have hsubφ : StrictMono (φ ∘ sub1) := hφ.comp hsub1
      have hN : Tendsto (fun j => m (φ (sub1 j))) atTop atTop := hmT.comp hsubφ.tendsto_atTop
      have hy_sub : Tendsto (fun j => y (φ (sub1 j))) atTop (𝓝 x) :=
        hyT.comp hsubφ.tendsto_atTop
      have hfinj : ∀ j, (X (m (φ (sub1 j)))).Finite := fun j =>
        (hfin (m (φ (sub1 j))) (hzw (sub1 j)).2.2.2).1
      have hH : ∀ j, height linfNorm (X (m (φ (sub1 j)))) (zw (sub1 j)) ≠ ⊤ := fun j =>
        coneGap_height_ne_top hd0 (hfinj j) _
      have hS' : ∀ j, ((⌊((m (φ (sub1 j)) : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊ : ℕ) : ℕ∞) ≤
          height linfNorm (X (m (φ (sub1 j)))) (zw (sub1 j)) := fun j =>
        ((hmemS (φ (sub1 j)) (zw (sub1 j))).1 (hzw (sub1 j)).1).2.2
      have hlow : ((h0 - t : ℝ) : EReal) ≤ upperHalfRelaxedLimit (coneGapU X) zb :=
        coneGap_limit_lower hd0 hth hN hlim1 hH hS'
      have hzbrt : zb ∈ Metric.closedBall x rt := Metric.closedBall_subset_closedBall hrrt hzbC
      have hgz : (upperHalfRelaxedLimit (coneGapU X) zb).toReal ≤ ψ zb := htouch' zb hzbrt
      have hzC0 : ∀ j, zw (sub1 j) ∈ Metric.closedBall x r0 := fun j =>
        Metric.closedBall_subset_closedBall hrr0 (hzw (sub1 j)).2.2.1
      have hy_ev : ∀ᶠ j in atTop, y (φ (sub1 j)) ∈ Metric.closedBall x r0 :=
        hy_sub.eventually (Metric.closedBall_mem_nhds x hr0)
      have hTj : ∀ᶠ j in atTop, ψ (zw (sub1 j)) ≤ ψ (y (φ (sub1 j))) +
          (1 - ε) * ⟪gradient ψ x, zw (sub1 j) - y (φ (sub1 j))⟫_ℝ := by
        filter_upwards [hy_ev] with j hj
        exact hTay _ hj _ (hzC0 j) ((hmemS (φ (sub1 j)) (zw (sub1 j))).1 (hzw (sub1 j)).1).2.1
      have hzbball : zb ∈ Metric.ball x δ := Metric.closedBall_subset_ball hrδ hzbC
      have hψzb : ContinuousAt ψ zb :=
        hψV.continuousOn.continuousAt
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hzbball) hballV)
      have hψx : ContinuousAt ψ x :=
        hψV.continuousOn.continuousAt
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hballV)
      have hL1 : Tendsto (fun j => ψ (zw (sub1 j))) atTop (𝓝 (ψ zb)) :=
        hψzb.tendsto.comp hlim1
      have hL2 : Tendsto (fun j => ψ (y (φ (sub1 j)))) atTop (𝓝 (ψ x)) :=
        hψx.tendsto.comp hy_sub
      have hL3 : Tendsto (fun j => ⟪gradient ψ x, zw (sub1 j) - y (φ (sub1 j))⟫_ℝ) atTop
          (𝓝 ⟪gradient ψ x, zb - x⟫_ℝ) := tendsto_const_nhds.inner (hlim1.sub hy_sub)
      have hL4 := hL2.add (hL3.const_mul (1 - ε))
      have hkey1 : ψ zb ≤ ψ x + (1 - ε) * ⟪gradient ψ x, zb - x⟫_ℝ :=
        le_of_tendsto_of_tendsto hL1 hL4 hTj
      have hs_lim : ⟪gradient ψ x, zb - x⟫_ℝ ≤ -s := by
        refine le_of_tendsto_of_tendsto hL3 tendsto_const_nhds (Eventually.of_forall fun j => ?_)
        have hj := (hzw (sub1 j)).2.1
        rw [hpdef, inner_neg_left] at hj
        linarith
      rw [hbar zb] at hlow
      have hlow' : h0 - t ≤ (upperHalfRelaxedLimit (coneGapU X) zb).toReal :=
        EReal.coe_le_coe_iff.1 hlow
      have hmul : (1 - ε) * ⟪gradient ψ x, zb - x⟫_ℝ ≤ (1 - ε) * (-s) :=
        mul_le_mul_of_nonneg_left hs_lim (by linarith)
      linarith [hs1, hψx', hkey1, hgz, hlow', hmul, mul_pos hσpos ht]
    -- the eventual conditions at one index
    have hall : ∀ᶠ k in atTop, (∀ z ∈ S k, ⟪p, z - y k⟫_ℝ ≤ s) ∧
        h0 - σ * t ≤ coneGapU X (m k) (y k) ∧
        (∀ q' ∈ F, ((m k : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) *
          ((coneLongestChain K (X (m k) ∩ {w | w - y k ∈ coneInterval K q'})).toNat : ℝ) ≤
          g ks q' + σ * t) ∧ 1 ≤ m k := by
      filter_upwards [C2, hrec (σ * t) (by positivity), hMIev, hmT.eventually_ge_atTop 1]
        with k h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨k, hk2, hk3, hk4, hk5⟩ := hall.exists
    -- the chain bound at the index `k`
    have hMfin : (X (m k)).Finite := (hfin (m k) hk5).1
    have hSsub : S k ⊆ X (m k) := fun z hz => ((hmemS k z).1 hz).1
    have hSfin : (S k).Finite := hMfin.subset hSsub
    have hSdata : ∀ z ∈ S k, z - y k ∈ K ∧ ⟪p, z - y k⟫_ℝ ≤ s :=
      fun z hz => ⟨((hmemS k z).1 hz).2.1, hk2 z hz⟩
    have hchain := coneGap_chain_le_sup h0K hKa hp hSsub hSfin hSdata hFcov
    obtain ⟨q1, hq1F, hq1eq⟩ := Finset.exists_mem_eq_sup F hFne
      (fun q' => coneLongestChain K (X (m k) ∩ {w | w - y k ∈ coneInterval K q'}))
    have hchain1 : coneLongestChain K (S k) ≤
        coneLongestChain K (X (m k) ∩ {w | w - y k ∈ coneInterval K q1}) :=
      hchain.trans_eq hq1eq
    have hf1 : coneLongestChain K (X (m k) ∩ {w | w - y k ∈ coneInterval K q1}) ≠ ⊤ :=
      ne_top_of_le_ne_top (hMfin.subset Set.inter_subset_left).encard_lt_top.ne
        (coneLongestChain_le_encard_of_subset K _)
    have hL : coneLongestChain K (S k) ≠ ⊤ := ne_top_of_le_ne_top hf1 hchain1
    -- the height bound (T) at the index `k`
    have hT := thm81HeightBound_holds d (X (m k)) hMfin ks
      (⌊((m k : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊) (y k)
    have hTS : {z : Space d | z ∈ X (m k) ∧ z - y k ∈ linfCone ks.1 ks.2 ∧
        ((⌊((m k : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊ : ℕ) : ℕ∞) ≤
          height linfNorm (X (m k)) z} = S k :=
      Set.ext fun z => (hmemS k z).symm
    rw [hTS] at hT
    have hHne : height linfNorm (X (m k)) (y k) ≠ ⊤ := coneGap_height_ne_top hd0 hMfin (y k)
    have hreal_bd := coneGap_toNat_le_add hHne hL hT
    have hfl := coneGap_scaled_floor_le (d := d) hk5 (c := h0 - t) hth
    have hnn : (0 : ℝ) ≤ ((m k : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul1 := mul_le_mul_of_nonneg_left hreal_bd hnn
    have hdistr := mul_add (((m k : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
      ((⌊((m k : ℕ) : ℝ) ^ (1 / (d : ℝ)) * (h0 - t)⌋₊ : ℕ) : ℝ)
      ((coneLongestChain K (S k)).toNat : ℝ)
    have hLL1 := coneGap_toNat_mono hL hf1 hchain1
    have hmul2 := mul_le_mul_of_nonneg_left hLL1 hnn
    have hq1g := hk4 q1 hq1F
    have hrescaled : coneGapU X (m k) (y k) = ((m k : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) *
        ((height linfNorm (X (m k)) (y k)).toNat : ℝ) := rfl
    rw [hrescaled] at hk3
    have hgq1 : t - 2 * σ * t ≤ g ks q1 := by
      linarith [hk3, hmul1, hdistr, hfl, hmul2, hq1g]
    have hq1int := (hFprop q1 hq1F).1
    have hq1ip := (hFprop q1 hq1F).2
    refine ⟨q1, hq1int, ?_⟩
    have hmul3 : (1 + ρ) * (t - 2 * σ * t) ≤ (1 + ρ) * g ks q1 :=
      mul_le_mul_of_nonneg_left hgq1 (by linarith)
    linarith [harith, hq1ip, hmul3]
  -- conclude from the key inequality
  have hnonneg : 0 ≤ coneHamiltonian (linfCone ks.1 ks.2) (g ks) (-gradient ψ x) :=
    compCore_coneHamiltonian_nonneg (hg ks).2.2.1 _
  have hle : coneHamiltonian (linfCone ks.1 ks.2) (g ks) (-gradient ψ x) ≤ 1 := by
    refine le_of_forall_pos_le_add fun ρ hρ => ?_
    obtain ⟨q, hq, hineq⟩ := key ρ hρ
    have hpd : -gradient ψ x ∈ dualCone (linfCone ks.1 ks.2) := by
      intro q' hq'
      by_cases h0q : q' = 0
      · simp [h0q]
      · have hneq := hneg q' hq' h0q
        rw [inner_neg_left]
        linarith
    have hgq : 0 < g ks q := (hg ks).2.2.1 q hq
    have hcH : coneHamiltonian (linfCone ks.1 ks.2) (g ks) (-gradient ψ x) ≤
        ⟪-gradient ψ x, q⟫_ℝ / g ks q := by
      unfold coneHamiltonian
      rw [if_pos hpd]
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro r ⟨q2, hq2, rfl⟩
        exact div_nonneg (hpd q2 (interior_subset hq2)) (le_of_lt ((hg ks).2.2.1 q2 hq2))
      · exact ⟨q, hq, rfl⟩
    have hdiv : ⟪-gradient ψ x, q⟫_ℝ / g ks q ≤ 1 + ρ := by
      rw [div_le_iff₀ hgq]
      linarith [hineq]
    linarith
  exact pow_le_one₀ hnonneg hle

end ParetoPeeling.HigherDim
