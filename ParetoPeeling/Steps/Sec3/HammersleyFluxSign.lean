import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Flux signs and ordered discrepancies

For ordered discrepancies, the sign of the net number crossing a spatial
cutoff locates the distinguished discrepancy relative to that cutoff.
-/

open Filter Topology

namespace ParetoPeeling

/-- The signed discrepancy flux at a spatial cutoff. Positive particles
contribute on the left and negative particles contribute on the right. -/
def hammersleyDiscrepancyFlux {α : Type} [LinearOrder α]
    (positive negative : Finset α) (x : α) : ℤ :=
  ((positive.filter (fun y => y ≤ x)).card : ℤ) -
    ((negative.filter (fun y => x < y)).card : ℤ)

/-- Negative discrepancy flux forces the distinguished point to lie to the
right of the cutoff, when every negative point lies at or to its left. -/
theorem lt_of_hammersleyDiscrepancyFlux_neg {α : Type} [LinearOrder α]
    (positive negative : Finset α) (x d : α)
    (hneg : ∀ y ∈ negative, y ≤ d)
    (hflux : hammersleyDiscrepancyFlux positive negative x < 0) : x < d := by
  classical
  have hn : 0 < (negative.filter (fun y => x < y)).card := by
    unfold hammersleyDiscrepancyFlux at hflux
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hn
  exact (Finset.mem_filter.mp hy).2.trans_le (hneg y (Finset.mem_filter.mp hy).1)

/-- Positive discrepancy flux forces the distinguished point to lie at or
to the left of the cutoff, when every positive point lies at or to its right. -/
theorem le_of_hammersleyDiscrepancyFlux_pos {α : Type} [LinearOrder α]
    (positive negative : Finset α) (x d : α)
    (hpos : ∀ y ∈ positive, d ≤ y)
    (hflux : 0 < hammersleyDiscrepancyFlux positive negative x) : d ≤ x := by
  classical
  have hp : 0 < (positive.filter (fun y => y ≤ x)).card := by
    unfold hammersleyDiscrepancyFlux at hflux
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hp
  exact (hpos y (Finset.mem_filter.mp hy).1).trans (Finset.mem_filter.mp hy).2

/-- Asymptotic upper and lower linear barriers determine a trajectory's
velocity. -/
theorem tendsto_velocity_of_linear_barriers (d : ℝ → ℝ) (v : ℝ)
    (hlower : ∀ a < v, ∀ᶠ t : ℝ in atTop, a * t < d t)
    (hupper : ∀ b > v, ∀ᶠ t : ℝ in atTop, d t ≤ b * t) :
    Tendsto (fun t => d t / t) atTop (𝓝 v) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hlower a ha, eventually_gt_atTop (0 : ℝ)] with t h ht
    exact (lt_div_iff₀ ht).2 h
  · intro b hb
    let c := (v + b) / 2
    have hvc : v < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    filter_upwards [hupper c hvc, eventually_gt_atTop (0 : ℝ)] with t h ht
    exact ((div_le_iff₀ ht).2 h).trans_lt hcb

end ParetoPeeling
