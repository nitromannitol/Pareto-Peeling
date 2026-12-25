import ParetoPeeling.Steps.Sec3.HammersleyRankedCoupledVelocity

/-! # Uniqueness of ranked discrepancies

A positive rank determines a unique discrepancy independently of the
finite cutoff used to identify it.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Points in a finite ordered set are uniquely determined by the number
of points at or to their left. -/
theorem Finset.eq_of_equal_leftRank {α : Type*} [LinearOrder α]
    (D : Finset α) {x y : α} (hx : x ∈ D) (hy : y ∈ D)
    (hrank : (D.filter (fun z => z ≤ x)).card = (D.filter (fun z => z ≤ y)).card) : x = y := by
  classical
  have hlt {a b : α} (hb : b ∈ D) (hab : a < b) :
      (D.filter (fun z => z ≤ a)).card < (D.filter (fun z => z ≤ b)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      obtain ⟨hzD, hza⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzD, hza.trans hab.le⟩
    · intro heq
      have hb' : b ∈ D.filter (fun z => z ≤ b) := Finset.mem_filter.mpr ⟨hb, le_rfl⟩
      rw [← heq] at hb'
      exact (not_le_of_gt hab) (Finset.mem_filter.mp hb').2
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact (ne_of_lt (hlt hy hxy) hrank).elim
  · exact hxy
  · exact (ne_of_gt (hlt hx hyx) hrank).elim

/-- A coupled discrepancy rank has a unique location, even if it is
witnessed at different finite cutoffs. -/
theorem HammersleyCoupledRankWitness.unique {Z : Set Plane} {T γ δ : ℝ} {k : ℕ} {x y : ℝ}
    (hx : HammersleyCoupledRankWitness Z T γ δ k x)
    (hy : HammersleyCoupledRankWitness Z T γ δ k y) : x = y := by
  classical
  obtain ⟨hA, hB, hE, ht, R, hR, hxR, hxD, hxrank⟩ := hx
  obtain ⟨hA', hB', hE', ht', S, hS, hyS, hyD, hyrank⟩ := hy
  let M := max R S
  let D (r : ℝ) := hammersleyCoupledCloudUpper (hammersleyPoissonSources Z δ) hB
      (hammersleyCoupledPoissonEvents Z T γ δ) hE ht r \ 
    hammersleyCoupledCloudLower (hammersleyPoissonSources Z γ) hA
      (hammersleyCoupledPoissonEvents Z T γ δ) hE ht r
  have hRle : R ≤ M := le_max_left _ _
  have hSle : S ≤ M := le_max_right _ _
  have hresR : (D M).filter (fun z => z ≤ R) = D R :=
    hammersleyCoupledCloud_discrepancies_filter _ _ hA hB _ hE ht hR hRle
  have hresS : (D M).filter (fun z => z ≤ S) = D S :=
    hammersleyCoupledCloud_discrepancies_filter _ _ hA hB _ hE ht hS hSle
  change x ∈ D R at hxD
  change y ∈ D S at hyD
  change ((D R).filter (fun z => z ≤ x)).card = k at hxrank
  change ((D S).filter (fun z => z ≤ y)).card = k at hyrank
  have hxM : x ∈ D M := by
    rw [← hresR] at hxD
    exact (Finset.mem_filter.mp hxD).1
  have hyM : y ∈ D M := by
    rw [← hresS] at hyD
    exact (Finset.mem_filter.mp hyD).1
  have hrankx : ((D M).filter (fun z => z ≤ x)).card = k := by
    rw [hammersleyCoupledCloud_discrepancies_filter_of_le _ _ hA hB _ hE ht hR hRle hxR]
    exact hxrank
  have hranky : ((D M).filter (fun z => z ≤ y)).card = k := by
    rw [hammersleyCoupledCloud_discrepancies_filter_of_le _ _ hA hB _ hE ht hS hSle hyS]
    exact hyrank
  exact Finset.eq_of_equal_leftRank (D M) hxM hyM (hrankx.trans hranky.symm)

/-- Any selection of the removed-sink-ranked discrepancy has the same
almost-sure velocity. -/
theorem IsPoissonPointProcess.ae_rankedCoupledVelocity_of_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ)
    (d : ℕ → Ω → ℝ)
    (hrep : ∀ n : ℕ, ∀ᵐ ω ∂P,
      let k := (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat
      (k = 0 ∧ d n ω = 0) ∨ (0 < k ∧ HammersleyCoupledRankWitness (Z ω) ((n : ℝ) + 1) γ δ k (d n ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 (1 / (γ * δ))) := by
  obtain ⟨d₀, hvel, hrep₀⟩ := hZ.exists_rankedCoupledVelocity γ δ hγ hγδ
  have heq (n : ℕ) : ∀ᵐ ω ∂P, d n ω = d₀ n ω := by
    filter_upwards [hrep n, hrep₀ n] with ω h h₀
    rcases h with ⟨hk, hd⟩ | ⟨hk, hd⟩
    · rcases h₀ with ⟨_, hd₀⟩ | ⟨hk₀, _⟩
      · exact hd.trans hd₀.symm
      · omega
    · rcases h₀ with ⟨hk₀, _⟩ | ⟨_, hd₀⟩
      · omega
      · exact hd.unique hd₀
  filter_upwards [hvel, ae_all_iff.2 heq] with ω hω he
  convert hω using 1
  funext n
  rw [he n]

end ParetoPeeling
