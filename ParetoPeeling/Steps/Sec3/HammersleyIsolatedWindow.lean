import ParetoPeeling.Steps.Sec3.HammersleySurvivalAppend

/-! # Isolated-particle survival across a stationary window

A surviving isolated particle extends through a later short time interval,
using stationary particle counts as a barrier against escape.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- A surviving isolated discrepancy at a positive time extends to the end
of any later window shorter than the stationary source intensity. -/
theorem IsPoissonPointProcess.ae_isolated_survives_later_window
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (t s γ δ : ℝ)
    (ht : 0 < t) (hs : 0 ≤ s) (hsγ : s < γ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P,
      ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (_hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE₁ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) t γ δ))
        (hE₂ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ))
        (ht₁ : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) t γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) t γ δ, p.1 = q.1 → p = q)
        (ht₂ : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ, p.1 = q.1 → p = q)
        (r c : ℝ), 0 ≤ r →
        c ∉ hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
          (hammersleyCoupledPoissonEvents (Z ω) t γ δ) hE₁ ht₁ r →
        hammersleyCoupledCloudLower (insert 0 (hammersleyPoissonSources (Z ω) γ))
          (HammersleyLeftFinite.insert hA 0) (hammersleyCoupledPoissonEvents (Z ω) t γ δ) hE₁ ht₁ r =
          insert c (hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
            (hammersleyCoupledPoissonEvents (Z ω) t γ δ) hE₁ ht₁ r) →
        ∃ R : ℝ, r ≤ R ∧ ∃ c',
          c' ∉ hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
            (hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ) hE₂ ht₂ R ∧
          hammersleyCoupledCloudLower (insert 0 (hammersleyPoissonSources (Z ω) γ))
            (HammersleyLeftFinite.insert hA 0) (hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ) hE₂ ht₂ R =
            insert c' (hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
              (hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ) hE₂ ht₂ R) := by
  classical
  have hdom := hZ.ae_stationary_counts_dominate_event_window t s γ δ ht hs hsγ hγ hγδ
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [hdom, hcoord] with ω hdomω hc
  have hspace : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 1 = y 1 → x = y :=
    fun x hx y hy he => hc x hx y hy (Or.inr he)
  intro hA hB hE₁ hE₂ ht₁ ht₂ r c hr hc₁ heq₁
  let A := hammersleyPoissonSources (Z ω) γ
  let E₁ := hammersleyCoupledPoissonEvents (Z ω) t γ δ
  let E₂ := hammersleyCoupledPoissonEvents (Z ω) (t + s) γ δ
  let Ar := hammersleyCoupledCloudLower A hA E₁ hE₁ ht₁ r
  have hcCr : c ∈ hammersleyCoupledCloudLower (insert 0 A) (HammersleyLeftFinite.insert hA 0) E₁ hE₁ ht₁ r := by
    rw [heq₁]
    exact Finset.mem_insert_self _ _
  have hcr : c ≤ r := hammersleyCoupledCloudLower_le (insert 0 A) (HammersleyLeftFinite.insert hA 0)
    E₁ hE₁ ht₁ r c hcCr
  obtain ⟨m, hm⟩ := exists_nat_ge r
  have hlarge : ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ) + 1 := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨n, hn, hnr⟩ := (hdomω Ar.card).and hlarge |>.exists
  let R := (n : ℝ) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hδ : 0 < δ := hγ.trans_le hγδ
  let es₁ := hammersleyCoupledCloudEvents E₁ hE₁ ht₁ R
  let es₂ := hammersleyCoupledCloudEvents E₂ hE₂ ht₂ R
  have hp : es₁ <+: es₂ := hammersleyCoupledCloudEvents_time_prefix (Z ω) t (t + s) γ δ R
    (by linarith) hE₁ hE₂ ht₁ ht₂
  obtain ⟨tail, htail⟩ := hp
  let A₀ := (hA R).toFinset
  let At := hammersleyCoupledCloudLower A hA E₁ hE₁ ht₁ R
  let S := At.filter (fun x => c ≤ x)
  have hfilter : At.filter (fun x => x ≤ r) = Ar :=
    hammersleyCoupledCloudLower_filter A hA E₁ hE₁ ht₁ hr hnr
  have hlow : (At.filter (fun x => ¬ c ≤ x)).card ≤ Ar.card := by
    rw [← hfilter]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxA, (le_of_lt (lt_of_not_ge hxc)).trans hcr⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := At) (p := fun x => c ≤ x)
  have hcount := hn hA hB hE₁ hE₂ ht₁ ht₂ tail htail
  have hScard : (tail.map HammersleyCoupledEvent.lower).length < S.card := by
    simp only [List.length_map]
    change tail.length + Ar.card < At.card at hcount
    change (At.filter (fun x => c ≤ x)).card + _ = At.card at hsplit
    change _ < (At.filter (fun x => c ≤ x)).card
    omega
  have hfresh₁ := hammersleyCoupledLower_origin_fresh (Z ω) t γ δ R hγδ hδ hspace hA hB hE₁ ht₁
  have hfresh₂ := hammersleyCoupledLower_origin_fresh (Z ω) (t + s) γ δ R hγδ hδ hspace hA hB hE₂ ht₂
  have hstable := hammersleyCoupledCloudLower_isolated_consistent A hA E₁ hE₁ ht₁
    r R c hr hnr hfresh₁ hc₁ heq₁
  have hzero : (0 : ℝ) ∉ A₀ := by
    intro hx
    have hx' : (0 : ℝ) ∈ A ∩ Iic R := by simpa [A₀] using hx
    exact (lt_irrefl (0 : ℝ)) (hammersleyPoissonSources_subset_Ioi (Z ω) γ hx'.1)
  have ⟨hnd, havoidB, _⟩ := hammersleyCoupledUpdates_distinct_pos
    (Z ω) (t + s) γ δ R hδ hspace hB hE₂ ht₂
  have havoid (x : ℝ) (hx : x ∈ hammersleySinkUpdates (es₂.map HammersleyCoupledEvent.lower)) : x ∉ A₀ := by
    intro hxA
    have hxA' : x ∈ A ∩ Iic R := by simpa [A₀] using hxA
    have hxB : x ∈ (hB R).toFinset := by
      simpa using (show x ∈ hammersleyPoissonSources (Z ω) δ ∩ Iic R from
        ⟨hammersleyPoissonSources_mono (Z ω) hγδ hxA'.1, hxA'.2⟩)
    exact havoidB x hx hxB
  have hf : HammersleySinkEventsFresh (insert 0 A₀)
      (es₁.map HammersleyCoupledEvent.lower ++ tail.map HammersleyCoupledEvent.lower) := by
    rw [← List.map_append, htail]
    exact hfresh₂
  have hnd' : (hammersleySinkUpdates
      (es₁.map HammersleyCoupledEvent.lower ++ tail.map HammersleyCoupledEvent.lower)).Nodup := by
    rw [← List.map_append, htail]
    exact hnd
  have hinit : ∀ x ∈ hammersleySinkUpdates
      (es₁.map HammersleyCoupledEvent.lower ++ tail.map HammersleyCoupledEvent.lower), x ∉ A₀ := by
    rw [← List.map_append, htail]
    exact havoid
  have hstable' : c ∉ hammersleySinkEvolve A₀ (es₁.map HammersleyCoupledEvent.lower) ∧
      hammersleySinkEvolve (insert 0 A₀) (es₁.map HammersleyCoupledEvent.lower) =
        insert c (hammersleySinkEvolve A₀ (es₁.map HammersleyCoupledEvent.lower)) := by
    simpa only [hammersleyCoupledCloudLower, HammersleyLeftFinite.insert_toFinset hA 0 R hR,
      A₀, es₁, E₁, A] using hstable
  obtain ⟨c', hc', heq'⟩ := hammersleySinkEvolve_isolated_survives_append A₀ S
    (es₁.map HammersleyCoupledEvent.lower) (tail.map HammersleyCoupledEvent.lower) 0 c
    hzero hf hnd' hinit hstable'.1 hstable'.2 (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2) hScard
  refine ⟨R, hnr, c', ?_, ?_⟩
  · simpa only [← List.map_append, htail, hammersleyCoupledCloudLower, A₀, es₂, E₂, A] using hc'
  · simpa only [← List.map_append, htail, hammersleyCoupledCloudLower,
      HammersleyLeftFinite.insert_toFinset hA 0 R hR, A₀, es₂, E₂, A] using heq'

end ParetoPeeling
