import ParetoPeeling.Steps.Thm81.PhysicalPrismProbability
import ParetoPeeling.Steps.Thm81.PrismAnnularWitness

/-! Poisson occupancy bounds on the central prism box. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Occupied prism shells force height growth on the central box. -/
theorem poisson_physicalPrism_annular_height_le_tail {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hY : IsPoissonPointProcess P Y μ) (δ h ε : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 8 * ε < h)
    (q : ℝ) (hq : 0 ≤ q) (hεq : ε ≤ q) (r m : ℕ)
    (hradius : 8 * q < ((r : ℝ) + 1) * h)
    (hfin : ∀ ℓ t a s, μ (physicalPrismCell i j δ h ε (r + ℓ) t a s) < ∞)
    (hmean : ∀ ℓ < m, ∀ t a s,
      Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (μ (physicalPrismCell i j δ h ε (r + ℓ) t a s)).toReal) :
    P {ω | (Y ω).Finite ∧ ∃ x : Space d, (∀ k, |x k| ≤ q) ∧
        heightReal linfNorm (Y ω) (prismLinear i j δ x) < (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * (Fintype.card (PrismVertexLabel i) : ℝ))))) := by
  classical
  let p := Fintype.card (PrismVertexLabel i)
  let e : PrismVertexLabel i ≃ Fin p := Fintype.equivFin _
  have hp : 0 < p := Fintype.card_pos_iff.mpr ⟨(true, ⟨j, hji⟩, true)⟩
  let C : ℕ → Fin p → Set (Space d) := fun ℓ c =>
    physicalPrismCell i j δ h ε (r + ℓ) (e.symm c).1 (e.symm c).2.1.1 (e.symm c).2.2
  let Q : Set (Space d) := {z | ∃ x : Space d, (∀ k, |x k| ≤ q) ∧ prismLinear i j δ x = z}
  refine (measure_mono (t := {ω | (Y ω).Finite ∧ ∃ z ∈ Q,
    heightReal linfNorm (Y ω) z < (m : ℝ) / 4}) ?_).trans ?_
  · intro ω hω
    obtain ⟨hfinite, x, hx, hheight⟩ := hω
    exact ⟨hfinite, prismLinear i j δ x, ⟨x, hx, rfl⟩, hheight⟩
  apply poisson_ordered_shell_height_le_tail i hY m p hp C
    (fun ℓ => physicalPrismShell i j δ h ε (r + ℓ))
    Q
  · intro ℓ c
    exact measurableSet_physicalPrismCell i j hji δ h ε (ne_of_gt hδ) _ _ _ _
  · intro ℓ c
    exact hfin ℓ _ _ _
  · intro ℓ hℓ c
    exact hmean ℓ hℓ _ _ _
  · intro ℓ ℓ' c c' hne
    apply physicalPrismCell_disjoint i j hji δ h ε (ne_of_gt hδ) hh (by linarith)
      _ _ _ _ _ _ (e.symm c).2.1.2 _ _
    intro he
    apply hne
    simp only [Prod.mk.injEq] at he
    have hc : c = c' := e.symm.injective
      (Prod.ext he.2.1 (Prod.ext (Subtype.ext he.2.2.1) he.2.2.2))
    exact Prod.ext (by omega) hc
  · intro ω ℓ k hlt hocc x hx
    apply physicalPrismShell_witnesses i j hji δ h ε hδ hδ1 hh hε hgap (by omega) ?_ hx
    intro t a hai s
    obtain ⟨z, hzY, y, hy, he⟩ := hocc (e (t, ⟨a, hai⟩, s))
    simp only [Equiv.symm_apply_apply] at hy
    exact ⟨y, hy, he ▸ hzY⟩
  · intro ω ℓ hocc x hx
    obtain ⟨x, hx, rfl⟩ := hx
    have hr : 8 * q < (((r + ℓ : ℕ) : ℝ) + 1) * h := by
      have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      push_cast
      nlinarith
    apply physicalPrismShell_annular_witnesses i j hji δ h ε q hδ hδ1 hq hεq _ hr ?_ hx
    intro t a hai s
    obtain ⟨z, hzY, y, hy, he⟩ := hocc (e (t, ⟨a, hai⟩, s))
    simp only [Equiv.symm_apply_apply] at hy
    exact ⟨y, hy, he ▸ hzY⟩

/-- The prism-shell tail bound for a Poisson process of constant intensity
restricted to a domain containing the cells. -/
theorem poisson_restricted_physicalPrism_annular_height_le_tail {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Set (Space d)}
    {U : Set (Space d)} {n : ℕ} (hY : IsPoissonPointProcess P Y (poissonIntensity U n))
    (δ h ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h)
    (hε : 0 ≤ ε) (hgap : 8 * ε < h) (q : ℝ) (hq : 0 ≤ q) (hεq : ε ≤ q)
    (r m : ℕ) (hradius : 8 * q < ((r : ℝ) + 1) * h)
    (hsub : ∀ ℓ < m, ∀ t a s, physicalPrismCell i j δ h ε (r + ℓ) t a s ⊆ U)
    (hmean : Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
      (n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * ε) ^ d)) :
    P {ω | (Y ω).Finite ∧ ∃ x : Space d, (∀ k, |x k| ≤ q) ∧
        heightReal linfNorm (Y ω) (prismLinear i j δ x) < (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * (Fintype.card (PrismVertexLabel i) : ℝ))))) := by
  apply poisson_physicalPrism_annular_height_le_tail i j hji hY δ h ε hδ hδ1 hh hε hgap
    q hq hεq r m hradius
  · intro ℓ t a s
    exact poissonIntensity_physicalPrismCell_lt_top i j hji δ h ε (ne_of_gt hδ) U n (r + ℓ) t a s
  · intro ℓ hℓ t a s
    rw [poissonIntensity_physicalPrismCell_toReal i j hji δ h ε (ne_of_gt hδ) hε
      U n (r + ℓ) t a s (hsub ℓ hℓ t a s)]
    exact hmean

end ParetoPeeling.HigherDim
