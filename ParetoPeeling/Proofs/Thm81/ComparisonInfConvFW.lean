import ParetoPeeling.Proofs.Thm81.ComparisonInfConv
import ParetoPeeling.Statements.Thm81Replacement

/-! # Finite-witness property of the quadratic inf-convolution

The Pareto hull for `linfNorm` is translation equivariant, so the finite-witness property passes
to `b_ε(x) = inf_q (b(x - q) + ‖q‖² / (2ε))` (proof of the comparison,
finite-witness property for `b_ε`). -/

open Set
open scoped InnerProductSpace Topology

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

theorem mem_paretoHull_translate (A : Set (Space d)) (q x : Space d) :
    x ∈ paretoHull linfNorm A ↔ x - q ∈ paretoHull linfNorm ((fun z => z - q) '' A) := by
  constructor
  · intro hx y hy
    obtain ⟨a, haA, hlt⟩ := hx (y + q) (fun h => hy (by rw [← h]; abel))
    refine ⟨a - q, ⟨a, haA, rfl⟩, ?_⟩
    have e1 : a - q - (x - q) = a - x := by abel
    have e2 : a - q - y = a - (y + q) := by abel
    rw [e1, e2]
    exact hlt
  · intro hx y hy
    obtain ⟨a', ⟨a, haA, rfl⟩, hlt⟩ := hx (y - q) (fun h => hy (by
      have := congrArg (fun z => z + q) h
      simpa using this))
    refine ⟨a, haA, ?_⟩
    have e1 : a - q - (x - q) = a - x := by abel
    have e2 : a - q - (y - q) = a - y := by abel
    rw [e1, e2] at hlt
    exact hlt

theorem paretoHull_translate_eq (A : Set (Space d)) (q : Space d) :
    paretoHull linfNorm ((fun z => z - q) '' A) =
      (fun z => z - q) '' paretoHull linfNorm A := by
  ext z
  constructor
  · intro hz
    refine ⟨z + q, ?_, by abel⟩
    exact (mem_paretoHull_translate A q (z + q)).2 (by simpa using hz)
  · rintro ⟨w, hw, rfl⟩
    exact (mem_paretoHull_translate A q w).1 hw

theorem interior_paretoHull_translate (A : Set (Space d)) (q : Space d) :
    interior (paretoHull linfNorm ((fun z => z - q) '' A)) =
      (fun z => z - q) '' interior (paretoHull linfNorm A) := by
  rw [paretoHull_translate_eq]
  exact ((Homeomorph.subRight q).image_interior _).symm

/-- The finite-witness property passes to the quadratic inf-convolution of a nonnegative
finite-witness function. -/
theorem generalInfConvolution_hasFiniteWitnessProperty {b : Space d → ℝ} (hb : ∀ x, 0 ≤ b x)
    (hfw : HasFiniteWitnessProperty b) {ε : ℝ} (hε : 0 < ε) :
    HasFiniteWitnessProperty (generalInfConvolution b ε) := by
  intro F hF x hx
  obtain ⟨z0, hz0F, hmin⟩ := F.exists_min_image (generalInfConvolution b ε) hF
  refine ⟨z0, hz0F, ?_⟩
  have hle : generalInfConvolution b ε z0 ≤ generalInfConvolution b ε x := by
    unfold generalInfConvolution
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    have hxq : x - q ∈ interior (paretoHull linfNorm ((fun z => z - q) '' (F : Set (Space d)))) := by
      rw [interior_paretoHull_translate]
      exact ⟨x, hx, rfl⟩
    have hF' : ((F.image fun z => z - q)).Nonempty := hF.image _
    have hxq' : x - q ∈ interior (paretoHull linfNorm ((F.image fun z => z - q : Finset (Space d)) :
        Set (Space d))) := by
      rw [Finset.coe_image]
      exact hxq
    obtain ⟨z', hz'F', hbz'⟩ := hfw _ hF' (x - q) hxq'
    obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.1 hz'F'
    have h1 : generalInfConvolution b ε z0 ≤ generalInfConvolution b ε z := hmin z hzF
    have h2 : generalInfConvolution b ε z ≤ b (z - q) + ‖q‖ ^ 2 / (2 * ε) :=
      generalInfConvolution_le_competitor hb hε z q
    calc generalInfConvolution b ε z0 ≤ generalInfConvolution b ε z := h1
      _ ≤ b (z - q) + ‖q‖ ^ 2 / (2 * ε) := h2
      _ ≤ b (x - q) + ‖q‖ ^ 2 / (2 * ε) := by linarith
  exact hle

end ParetoPeeling.HigherDim
