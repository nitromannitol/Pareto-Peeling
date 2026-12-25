import ParetoPeeling.Steps.Thm81.TalagrandEventBound

/-! # Section and projection bounds for weighted disagreement

A weighted infimum over a product set is controlled by the infima over
a section and the projection of that set.
-/

open Set

namespace ParetoPeeling.HigherDim

/-- The section and projection estimate in the convex-distance induction. -/
theorem weighted_inf_le_section_projection
    {X Y : Type} [DecidableEq Y] (A : Set (X × Y)) (y : Y)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (a : ℝ) (ha : 0 ≤ a)
    (hsec : {x | (x, y) ∈ A}.Nonempty) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    sInf ((fun p : X × Y => f p.1 + if p.2 = y then 0 else a) '' A) ≤
      θ * sInf (f '' {x | (x, y) ∈ A}) +
        (1 - θ) * (sInf (f '' (Prod.fst '' A)) + a) := by
  let g : X × Y → ℝ := fun p => f p.1 + if p.2 = y then 0 else a
  have hb : BddBelow (g '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, z⟩, hA, rfl⟩
    dsimp [g]
    split <;> linarith [hf x]
  have hs : sInf (g '' A) ≤ sInf (f '' {x | (x, y) ∈ A}) := by
    apply le_csInf (hsec.image f)
    rintro _ ⟨x, hx, rfl⟩
    have h := csInf_le hb ⟨(x, y), hx, rfl⟩
    simpa [g] using h
  have hproj : sInf (g '' A) - a ≤ sInf (f '' (Prod.fst '' A)) := by
    have hne : (Prod.fst '' A).Nonempty := by
      obtain ⟨x, hx⟩ := hsec
      exact ⟨x, ⟨(x, y), hx, rfl⟩⟩
    apply le_csInf (hne.image f)
    rintro _ ⟨x, ⟨⟨x', z⟩, hxz, rfl⟩, rfl⟩
    have h := csInf_le hb ⟨(x', z), hxz, rfl⟩
    dsimp [g] at h
    split_ifs at h <;> linarith
  have hleft := mul_le_mul_of_nonneg_left hs hθ0
  have hright := mul_le_mul_of_nonneg_left (show sInf (g '' A) ≤
    sInf (f '' (Prod.fst '' A)) + a by linarith) (sub_nonneg.mpr hθ1)
  change sInf (g '' A) ≤ _
  nlinarith

end ParetoPeeling.HigherDim
