import ParetoPeeling.Steps.Sec3.HammersleyIsolatedWindow

/-! # Existence of the isolated Hammersley particle

Successive short stationary windows give a surviving isolated discrepancy at
every prescribed positive time.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- A finite-cutoff witness for the isolated particle at a given time. -/
def HammersleyIsolatedWitness (Z : Set Plane) (T γ δ c : ℝ) : Prop :=
  ∃ (hA : HammersleyLeftFinite (hammersleyPoissonSources Z γ))
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q)
    (R : ℝ), 0 ≤ R ∧
    c ∉ hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA
      (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R ∧
    hammersleyCoupledCloudLower (insert 0 (hammersleyPoissonSources Z γ))
      (HammersleyLeftFinite.insert hA 0) (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R =
      insert c (hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA
        (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R)

/-- An isolated particle exists almost surely at a short prescribed time. -/
theorem IsPoissonPointProcess.ae_exists_isolatedWitness_short
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 ≤ T) (hγ : 0 < γ) (hTγ : T < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, ∃ c, HammersleyIsolatedWitness (Z ω) T γ δ c := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  filter_upwards [hZ.ae_isolated_survives_short_time T γ δ hT hγ hTγ hγδ,
    poisson_hammersleySources_regular P Z hZ γ, poisson_hammersleySources_regular P Z hZ δ,
    poisson_hammersleyCoupledEvents_regular P Z hZ T γ δ hδ] with ω hsurv hA hB hE
  obtain ⟨n, hn⟩ := hsurv.exists
  obtain ⟨c, hc, heq⟩ := hn hA.1 hB.1 hE.1 hE.2
  refine ⟨c, hA.1, hE.1, hE.2, (n : ℝ) + 1, by positivity, hc, ?_⟩
  simpa only [hammersleyCoupledCloudLower,
    HammersleyLeftFinite.insert_toFinset hA.1 0 ((n : ℝ) + 1) (by positivity)] using heq

/-- Existence at a fixed positive time extends across a short later window. -/
theorem IsPoissonPointProcess.ae_exists_isolatedWitness_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (t s γ δ : ℝ)
    (ht : 0 < t) (hs : 0 ≤ s) (hsγ : s < γ) (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hprev : ∀ᵐ ω ∂P, ∃ c, HammersleyIsolatedWitness (Z ω) t γ δ c) :
    ∀ᵐ ω ∂P, ∃ c, HammersleyIsolatedWitness (Z ω) (t + s) γ δ c := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  filter_upwards [hprev, hZ.ae_isolated_survives_later_window t s γ δ ht hs hsγ hγ hγδ,
    poisson_hammersleySources_regular P Z hZ δ,
    poisson_hammersleyCoupledEvents_regular P Z hZ (t + s) γ δ hδ] with ω hprevω hstep hB hE₂
  obtain ⟨c, hA, hE₁, ht₁, r, hr, hc, heq⟩ := hprevω
  obtain ⟨R, hR, c', hc', heq'⟩ := hstep hA hB.1 hE₁ hE₂.1 ht₁ hE₂.2 r c hr hc heq
  exact ⟨c', hA, hE₂.1, hE₂.2, R, hr.trans hR, hc', heq'⟩

/-- An isolated Hammersley particle exists almost surely at every fixed
positive time. -/
theorem IsPoissonPointProcess.ae_exists_isolatedWitness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T γ δ : ℝ)
    (hT : 0 < T) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, ∃ c, HammersleyIsolatedWitness (Z ω) T γ δ c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (T / γ)
  let h := T / ((m : ℝ) + 1)
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos hT hden
  have hhγ : h < γ := by
    have hm' : T < (m : ℝ) * γ := (div_lt_iff₀ hγ).mp hm
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hstage (k : ℕ) : ∀ᵐ ω ∂P, ∃ c,
      HammersleyIsolatedWitness (Z ω) (((k : ℝ) + 1) * h) γ δ c := by
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zero_add, one_mul] using
        hZ.ae_exists_isolatedWitness_short h γ δ hh.le hγ hhγ hγδ
    | succ k ih =>
      have hstep := hZ.ae_exists_isolatedWitness_add (((k : ℝ) + 1) * h) h γ δ
        (by positivity) hh.le hhγ hγ hγδ ih
      convert hstep using 2
      push_cast
      ring
  have hfinal := hstage m
  have heq : ((m : ℝ) + 1) * h = T := by dsimp [h]; field_simp
  simpa only [heq] using hfinal

end ParetoPeeling
