import ParetoPeeling.Steps.Sec3.HammersleyIsolatedFresh

/-! # Short-time survival of an isolated particle

When the time horizon is shorter than the stationary source intensity, a
surviving source protects the isolated particle from escaping finite cutoffs.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- For a short time horizon, the isolated particle survives at every
sufficiently large integer cutoff, almost surely. -/
theorem IsPoissonPointProcess.ae_isolated_survives_short_time
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 ≤ T) (hγ : 0 < γ) (hTγ : T < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (_hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
      let R := (n : ℝ) + 1
      let A := (hA R).toFinset
      let events := (hammersleyCoupledCloudEvents
        (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R).map HammersleyCoupledEvent.lower
      ∃ c', c' ∉ hammersleySinkEvolve A events ∧
        hammersleySinkEvolve (insert 0 A) events = insert c' (hammersleySinkEvolve A events) := by
  classical
  have hdom := hZ.ae_sources_dominate_coupledEvents T γ δ hT hγ hTγ hγδ
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [hdom, hcoord] with ω hdomω hc
  have hspace : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 1 = y 1 → x = y :=
    fun x hx y hy he => hc x hx y hy (Or.inr he)
  filter_upwards [hdomω 0] with n hn
  intro hA hB hE hties
  let R := (n : ℝ) + 1
  let A := (hA R).toFinset
  let events := (hammersleyCoupledCloudEvents
    (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties R).map HammersleyCoupledEvent.lower
  have hcount : events.length < A.card := by
    have h := hn hE hties
    simp only [Nat.add_zero] at h
    have heq : (Z ω ∩ hammersleyBaseSourceStrip γ R).encard.toNat = A.card := by
      rw [← hammersleyPoissonSources_encard (Z ω) γ R hspace,
        (hA R).encard_eq_coe_toFinset_card]
      simp only [ENat.toNat_coe, A]
    rw [heq] at h
    simpa only [events, List.length_map, R] using h
  have hpos (x : ℝ) (hx : x ∈ A) : 0 < x := by
    have hx' : x ∈ hammersleyPoissonSources (Z ω) γ ∩ Iic R := by simpa [A] using hx
    exact hammersleyPoissonSources_subset_Ioi (Z ω) γ hx'.1
  have hzero : (0 : ℝ) ∉ A := by
    intro h
    have hp := hpos 0 h
    linarith
  have hδ : 0 < δ := hγ.trans_le hγδ
  have ⟨_, havoidB, _⟩ := hammersleyCoupledUpdates_distinct_pos
    (Z ω) T γ δ R hδ hspace hB hE hties
  have havoid (x : ℝ) (hx : x ∈ A) : x ∉ hammersleySinkUpdates events := by
    intro hup
    have hx' : x ∈ hammersleyPoissonSources (Z ω) γ ∩ Iic R := by simpa [A] using hx
    have hxB : x ∈ (hB R).toFinset := by
      simpa using (show x ∈ hammersleyPoissonSources (Z ω) δ ∩ Iic R from
        ⟨hammersleyPoissonSources_mono (Z ω) hγδ hx'.1, hx'.2⟩)
    exact havoidB x hup hxB
  have hf : HammersleySinkEventsFresh (insert 0 A) events :=
    hammersleyCoupledLower_origin_fresh (Z ω) T γ δ R hγδ hδ hspace hA hB hE hties
  exact hammersleySinkEvolve_isolated_survives_of_many_sources A A Finset.Subset.rfl events 0
    hzero (fun x hx => (hpos x hx).le) hcount havoid hf

end ParetoPeeling
