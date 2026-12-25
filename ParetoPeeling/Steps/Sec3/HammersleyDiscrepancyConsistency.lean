import ParetoPeeling.Steps.Sec3.HammersleyDiscrepancyGrowth
import ParetoPeeling.Steps.Sec3.HammersleyDiscrepancyIdentity

/-! # Consistency of coupled discrepancies

Discrepancies of coupled finite-cutoff evolutions agree on smaller rays.
Their ranks therefore compare with discrepancy counts at any cutoff.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Discrepancies at a larger cutoff restrict to discrepancies at the smaller
nonnegative cutoff. -/
theorem hammersleyCoupledCloud_discrepancies_filter
    (A B : Set ℝ) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B)
    (E : Set (ℝ × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ((hammersleyCoupledCloudUpper B hB E hE hties s \
      hammersleyCoupledCloudLower A hA E hE hties s).filter (fun y => y ≤ r)) =
      hammersleyCoupledCloudUpper B hB E hE hties r \
        hammersleyCoupledCloudLower A hA E hE hties r := by
  classical
  have hset : ((hammersleyCoupledCloudUpper B hB E hE hties s \
      hammersleyCoupledCloudLower A hA E hE hties s).filter (fun y => y ≤ r)) =
      (hammersleyCoupledCloudUpper B hB E hE hties s).filter (fun y => y ≤ r) \
        (hammersleyCoupledCloudLower A hA E hE hties s).filter (fun y => y ≤ r) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hset, hammersleyCoupledCloudUpper_filter B hB E hE hties hr hrs,
    hammersleyCoupledCloudLower_filter A hA E hE hties hr hrs]

/-- Filtering discrepancies at a cutoff below both rays is independent of
which finite cloud cutoff is used. -/
theorem hammersleyCoupledCloud_discrepancies_filter_of_le
    (A B : Set ℝ) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B)
    (E : Set (ℝ × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    {r s x : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hxr : x ≤ r) :
    ((hammersleyCoupledCloudUpper B hB E hE hties s \
      hammersleyCoupledCloudLower A hA E hE hties s).filter (fun y => y ≤ x)) =
    ((hammersleyCoupledCloudUpper B hB E hE hties r \
      hammersleyCoupledCloudLower A hA E hE hties r).filter (fun y => y ≤ x)) := by
  classical
  have h := hammersleyCoupledCloud_discrepancies_filter A B hA hB E hE hties hr hrs
  have h' := congrArg (Finset.filter (fun y : ℝ => y ≤ x)) h
  have hset : ∀ D : Finset ℝ, (D.filter (fun y => y ≤ r)).filter (fun y => y ≤ x) =
      D.filter (fun y => y ≤ x) := by
    intro D
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy, _⟩, hyx⟩
      exact ⟨hy, hyx⟩
    · rintro ⟨hy, hyx⟩
      exact ⟨⟨hy, hyx.trans hxr⟩, hyx⟩
  simpa only [hset] using h'

/-- A discrepancy rank at one cutoff bounds the particle-count difference
on every nonnegative ray, according to which side of the mark the ray lies. -/
theorem hammersleyCoupledCloud_rank_bounds
    (A B : Set ℝ) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B) (hAB : A ⊆ B)
    (E : Set (ℝ × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    (R d x : ℝ) (hR : 0 ≤ R) (hdR : d ≤ R) (hx : 0 ≤ x) (k : ℕ)
    (hrank : ((hammersleyCoupledCloudUpper B hB E hE hties R \
      hammersleyCoupledCloudLower A hA E hE hties R).filter (fun y => y ≤ d)).card = k) :
    (d ≤ x → k ≤ (hammersleyCoupledCloudUpper B hB E hE hties x).card -
      (hammersleyCoupledCloudLower A hA E hE hties x).card) ∧
    (x < d → (hammersleyCoupledCloudUpper B hB E hE hties x).card -
      (hammersleyCoupledCloudLower A hA E hE hties x).card ≤ k) := by
  classical
  let M := max R x
  let D (r : ℝ) := hammersleyCoupledCloudUpper B hB E hE hties r \ 
    hammersleyCoupledCloudLower A hA E hE hties r
  have hRx : R ≤ M := le_max_left R x
  have hxM : x ≤ M := le_max_right R x
  have hmark : (D M).filter (fun y => y ≤ d) = (D R).filter (fun y => y ≤ d) :=
    hammersleyCoupledCloud_discrepancies_filter_of_le A B hA hB E hE hties hR hRx hdR
  have hray : (D M).filter (fun y => y ≤ x) = (D x).filter (fun y => y ≤ x) :=
    hammersleyCoupledCloud_discrepancies_filter_of_le A B hA hB E hE hties hx hxM le_rfl
  have hxself : (D x).filter (fun y => y ≤ x) = D x := by
    apply Finset.filter_eq_self.mpr
    intro y hy
    have hyB : y ∈ hammersleyCoupledCloudUpper B hB E hE hties x := (Finset.mem_sdiff.mp hy).1
    exact hammersleyCoupledCloudUpper_le B hB E hE hties x y hyB
  have hcard : (D x).card = (hammersleyCoupledCloudUpper B hB E hE hties x).card -
      (hammersleyCoupledCloudLower A hA E hE hties x).card :=
    Finset.card_sdiff_of_subset (hammersleyCoupledCloud_mono A B hA hB hAB E hE hties x)
  have hrank' : ((D M).filter (fun y => y ≤ d)).card = k := by rw [hmark, hrank]
  have hray' : ((D M).filter (fun y => y ≤ x)).card =
      (hammersleyCoupledCloudUpper B hB E hE hties x).card -
        (hammersleyCoupledCloudLower A hA E hE hties x).card := by rw [hray, hxself, hcard]
  constructor
  · intro hdx
    have hsub : (D M).filter (fun y => y ≤ d) ⊆ (D M).filter (fun y => y ≤ x) := by
      intro y hy
      obtain ⟨hyD, hyd⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyD, hyd.trans hdx⟩
    have h := Finset.card_le_card hsub
    rwa [hrank', hray'] at h
  · intro hxd
    have hsub : (D M).filter (fun y => y ≤ x) ⊆ (D M).filter (fun y => y ≤ d) := by
      intro y hy
      obtain ⟨hyD, hyx⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyD, hyx.trans hxd.le⟩
    have h := Finset.card_le_card hsub
    rwa [hray', hrank'] at h

end ParetoPeeling
