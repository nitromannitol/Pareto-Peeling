import ParetoPeeling.Steps.Sec3.PlanarHammersley
import ParetoPeeling.Proofs.Sec3.LongestChain

/-! # Hammersley representation of finite clouds

A finite planar cloud without coordinate ties admits a time ordering, and
its longest chain is represented by the corresponding particle updates.
-/

open Set Filter MeasureTheory
open scoped ENNReal

namespace ParetoPeeling

/-- A finite planar set with distinct coordinates can be listed in increasing
first-coordinate order with distinct second coordinates. -/
theorem finite_exists_time_ordered_list {A : Set Plane} (hA : A.Finite)
    (hcoord : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y) :
    ∃ L : List Plane, {p | p ∈ L} = A ∧
      L.Pairwise (fun p q => p 0 < q 0) ∧ (L.map fun p => p 1).Nodup := by
  classical
  let r (p q : Plane) : Prop := p 0 ≤ q 0
  letI : Std.Total r := ⟨fun p q => le_total (p 0) (q 0)⟩
  letI : IsTrans Plane r := ⟨fun _ _ _ => le_trans⟩
  let L := hA.toFinset.toList.mergeSort (fun p q => decide (r p q))
  have hperm : L.Perm hA.toFinset.toList := List.mergeSort_perm _ _
  have hmem : ∀ p, p ∈ L ↔ p ∈ A := by
    intro p
    rw [hperm.mem_iff]
    simp
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hle : L.Pairwise r := List.pairwise_mergeSort' r _
  have htime : L.Pairwise (fun p q => p 0 < q 0) := by
    apply List.pairwise_iff_forall_sublist.mpr
    intro p q hpq
    have hp := (hmem p).mp (hpq.subset (by simp))
    have hq := (hmem q).mp (hpq.subset (by simp))
    have hne : p ≠ q := List.pairwise_iff_forall_sublist.mp hnodup hpq
    have hle' : p 0 ≤ q 0 := List.pairwise_iff_forall_sublist.mp hle hpq
    exact lt_of_le_of_ne hle' (fun he => hne (hcoord p hp q hq (Or.inl he)))
  have hspatial : (L.map fun p => p 1).Nodup := by
    apply (List.nodup_map_iff_inj_on hnodup).mpr
    intro p hp q hq he
    exact hcoord p ((hmem p).mp hp) q ((hmem q).mp hq) (Or.inr he)
  refine ⟨L, ?_, htime, hspatial⟩
  ext p
  exact hmem p

/-- A finite planar set without coordinate ties has a Hammersley particle
representation of its longest-chain length. -/
theorem finite_longestChain_eq_hammersleyEvolve {A : Set Plane} (hA : A.Finite)
    (hcoord : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y) :
    ∃ L : List Plane, {p | p ∈ L} = A ∧
      L.Pairwise (fun p q => p 0 < q 0) ∧ (L.map fun p => p 1).Nodup ∧
      longestChain A = ((hammersleyEvolve ∅ (L.map fun p => p 1)).card : ℕ∞) := by
  obtain ⟨L, hL, ht, hs⟩ := finite_exists_time_ordered_list hA hcoord
  refine ⟨L, hL, ht, hs, ?_⟩
  rw [← hL]
  exact longestChain_eq_hammersleyEvolve_card L ht hs

/-- The restriction of a diffuse Poisson cloud to a finite-intensity set
almost surely admits the finite Hammersley representation. -/
theorem poisson_longestChain_eq_hammersleyEvolve
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Set Plane)
    (μ : Measure Plane) (hY : IsPoissonPointProcess P Y μ)
    (hμ : ∀ K : Set Plane, IsCompact K → ∃ C : ℝ, ∀ A : Set Plane,
      MeasurableSet A → A ⊆ K → μ A ≤ ENNReal.ofReal C * volume A)
    (B : Set Plane) (hB : MeasurableSet B) (hμB : μ B < ∞) :
    ∀ᵐ ω ∂P, ∃ L : List Plane, {p | p ∈ L} = Y ω ∩ B ∧
      L.Pairwise (fun p q => p 0 < q 0) ∧ (L.map fun p => p 1).Nodup ∧
      longestChain (Y ω ∩ B) =
        ((hammersleyEvolve ∅ (L.map fun p => p 1)).card : ℕ∞) := by
  filter_upwards [hY.ae_finite_inter hB hμB, prop31NoTiesStep_holds Ω P Y μ hY hμ]
    with ω hfinite hcoord
  exact finite_longestChain_eq_hammersleyEvolve hfinite
    (fun x hx y hy h => hcoord x hx.1 y hy.1 h)

end ParetoPeeling
