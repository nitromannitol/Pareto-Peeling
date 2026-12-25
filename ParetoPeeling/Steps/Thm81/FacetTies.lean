import ParetoPeeling.Steps.Thm81.ConeInterior

/-! Reduction of cone-facet ties to ties of linear coordinate projections. -/

open Set MeasureTheory
open scoped Topology ENNReal

namespace ParetoPeeling.HigherDim

/-- Injectivity of the coordinate sum and difference projections on a cloud
rules out comparable distinct points on the boundary of a signed cone. -/
theorem no_cone_facet_ties_of_projection_injective {d : ℕ}
    (k : Fin d) (s : Bool) (A : Set (Space d))
    (hdiff : ∀ j : Fin d, j ≠ k → Set.InjOn (fun x : Space d => x j - x k) A)
    (hsum : ∀ j : Fin d, j ≠ k → Set.InjOn (fun x : Space d => x j + x k) A) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ConeLE (linfCone k s) x y →
      y - x ∈ interior (linfCone k s) := by
  intro x hx y hy hxy hcone
  by_contra hnot
  have hn : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  obtain ⟨j, hj, heq | heq⟩ :=
    linfCone_facet_of_not_mem_interior k s (y - x) hcone hn hnot
  · apply hxy
    apply hdiff j hj hx hy
    simp only [PiLp.sub_apply] at heq
    dsimp
    linarith
  · apply hxy
    apply hsum j hj hx hy
    simp only [PiLp.sub_apply] at heq
    dsimp
    linarith

/-- Projection injectivity supplies the general-position condition needed
for integrability of the longest signed-cone chain. -/
theorem poisson_linf_chain_integrable_of_ae_projection_injective {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (k : Fin d) (s : Bool)
    (hties : ∀ᵐ ω ∂P, ∀ j : Fin d, j ≠ k →
      Set.InjOn (fun x : Space d => x j - x k) (X ω ∩ B) ∧
      Set.InjOn (fun x : Space d => x j + x k) (X ω ∩ B)) :
    Integrable (fun ω => ((coneLongestChain (linfCone k s) (X ω ∩ B)).toNat : ℝ)) P := by
  apply poisson_linf_chain_integrable_of_ae_no_facet_ties hX B hB hfin k s
  filter_upwards [hties] with ω hω
  exact no_cone_facet_ties_of_projection_injective k s (X ω ∩ B)
    (fun j hj => (hω j hj).1) (fun j hj => (hω j hj).2)

end ParetoPeeling.HigherDim
