import ParetoPeeling.Steps.Sec3.HammersleyChains
import ParetoPeeling.Steps.Sec3.PlanarChainConcentration

/-! # Planar chains and Hammersley particles

The longest chain in a time-ordered planar configuration is represented by
Hammersley's finite particle evolution on its second coordinates.
-/

namespace ParetoPeeling

/-- The planar componentwise order embeds into the product order. -/
def planarOrderEmbedding : CompLE ↪r (fun p q : ℝ × ℝ => p.1 ≤ q.1 ∧ p.2 ≤ q.2) where
  toFun p := (p 0, p 1)
  inj' := by
    intro p q hpq
    apply PiLp.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst hpq
    · exact congrArg Prod.snd hpq
  map_rel_iff' := by
    intro p q
    rfl

/-- For planar points in increasing first-coordinate order with distinct
second coordinates, the longest chain equals the Hammersley particle count. -/
theorem longestChain_eq_hammersleyEvolve_card
    (points : List Plane)
    (htime : points.Pairwise (fun p q => p 0 < q 0))
    (hspatial : (points.map fun p => p 1).Nodup) :
    longestChain {p | p ∈ points} =
      ((hammersleyEvolve ∅ (points.map fun p => p 1)).card : ℕ∞) := by
  classical
  let L := points.map planarOrderEmbedding
  have ht : L.Pairwise (fun p q => p.1 < q.1) := by
    dsimp only [L]
    rw [List.pairwise_map]
    exact htime
  have hcoords : L.map Prod.snd = points.map (fun p => p 1) := by
    dsimp only [L]
    rw [List.map_map]
    rfl
  have hs : (L.map Prod.snd).Nodup := by
    rw [hcoords]
    exact hspatial
  have hset : planarOrderEmbedding '' {p | p ∈ points} = {p | p ∈ L} := by
    ext p
    simp only [Set.mem_image, Set.mem_setOf_eq, L, List.mem_map]
  rw [longestChain_eq_chainHeight, ← Set.chainHeight_eq_of_relEmbedding _ planarOrderEmbedding, hset]
  rw [← hcoords]
  exact chainHeight_eq_hammersleyEvolve_card L ht hs

end ParetoPeeling
