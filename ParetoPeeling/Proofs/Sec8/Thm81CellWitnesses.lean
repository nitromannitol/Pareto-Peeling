import ParetoPeeling.Proofs.Sec8.Thm81PhysicalCones
import ParetoPeeling.Proofs.Sec8.Thm81

/-! Occupied outer prism cells provide all six strict physical cone witnesses. -/

namespace ParetoPeeling.Thm81

/-- The upper and lower outer vertices with the same first-coordinate sign
as a given inner vertex. -/
lemma prismVertex_vertical_witnesses (c : Fin 8) :
    ∃ cp cm : Fin 8,
      prismVertex cp 0 = prismVertex c 0 ∧ prismVertex cp 1 = 0 ∧ prismVertex cp 2 = 1 ∧
      prismVertex cm 0 = prismVertex c 0 ∧ prismVertex cm 1 = 0 ∧ prismVertex cm 2 = -1 := by
  rcases prismVertex_first c with hc | hc
  · refine ⟨2, 3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [hc]
    all_goals first
      | change (1 : ℝ) = 1
      | change (0 : ℝ) = 0
      | change (-1 : ℝ) = -1
    all_goals rfl
  · refine ⟨6, 7, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [hc]
    all_goals first
      | change (0 : ℝ) = 0
      | change (1 : ℝ) = 1
      | change (-1 : ℝ) = -1
    all_goals rfl

/-- If every outer vertex cell is occupied, each point in a sufficiently
inner normalized vertex cell has six strict physical cone witnesses. -/
theorem normalizedPrismCell_hasStrictSignedConeWitnesses
    {δ h r R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h)
    (hr : 0 ≤ r) (hgap : r + 1 ≤ R) {c : Fin 8} {x : Space3}
    (hx : prismCoordinates δ h x ∈ normalizedPrismCell (1 / 8) r c) {A : Set Space3}
    (hA : ∀ d : Fin 8, ∃ y ∈ A, prismCoordinates δ h y ∈ normalizedPrismCell (1 / 8) R d) :
    HasStrictSignedConeWitnesses A x := by
  obtain ⟨cp, cm, hcp0, hcp1, hcp2, hcm0, hcm1, hcm2⟩ := prismVertex_vertical_witnesses c
  intro i
  fin_cases i
  · obtain ⟨a, ha, hac⟩ := hA 0
    obtain ⟨b, hb, hbc⟩ := hA 5
    have hp := normalizedPrismCell_first_cone hr hgap hx hac
    have hm := normalizedPrismCell_first_cone_neg hr hgap hx hbc
    refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
    · apply prismCoordinates_first_cone hδ hh (a - x)
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hp.1
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hp.2
    · apply negative_strictCoordinateCone (b - x) 0
      rw [neg_sub]
      apply prismCoordinates_first_cone hδ hh (x - b)
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hm.1
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hm.2
  · obtain ⟨a, ha, hac⟩ := hA 4
    obtain ⟨b, hb, hbc⟩ := hA 1
    have hp := normalizedPrismCell_second_cone hr hgap hx hac
    have hm := normalizedPrismCell_second_cone_neg hr hgap hx hbc
    refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
    · apply prismCoordinates_second_cone hδ hh (a - x)
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hp.1
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hp.2
    · apply negative_strictCoordinateCone (b - x) 1
      rw [neg_sub]
      apply prismCoordinates_second_cone hδ hh (x - b)
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hm.1
      · simpa only [prismCoordinates_sub, Pi.sub_apply] using hm.2
  · obtain ⟨a, ha, hac⟩ := hA cp
    obtain ⟨b, hb, hbc⟩ := hA cm
    have hp := normalizedPrismCell_third_cone hr hgap hcp0 hcp1 hcp2 hx hac
    have hm := normalizedPrismCell_third_cone_neg hr hgap hcm0 hcm1 hcm2 hx hbc
    refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
    · apply prismCoordinates_third_cone hδ hδ1 hh (a - x)
      simpa only [prismCoordinates_sub, Pi.sub_apply] using hp
    · apply negative_strictCoordinateCone (b - x) 2
      rw [neg_sub]
      apply prismCoordinates_third_cone hδ hδ1 hh (x - b)
      simpa only [prismCoordinates_sub, Pi.sub_apply] using hm

/-- Every point of an inner physical cell has six strict cone witnesses in an
occupied outer shell. -/
theorem prismCell_hasStrictSignedConeWitnesses {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) {ℓ ℓ' : ℕ} (hℓ : ℓ < ℓ') {c : Fin 8} {x : Space3}
    (hx : x ∈ prismCell δ h (1 / 8) ℓ c) {A : Set Space3}
    (hA : ∀ d : Fin 8, ∃ y ∈ A, y ∈ prismCell δ h (1 / 8) ℓ' d) :
    HasStrictSignedConeWitnesses A x := by
  have hcast : (ℓ : ℝ) + 1 ≤ (ℓ' : ℝ) := by exact_mod_cast hℓ
  exact normalizedPrismCell_hasStrictSignedConeWitnesses hδ hδ1 hh (by positivity)
    (by linarith) hx hA

/-- The origin has all six strict cone witnesses in any occupied prism shell. -/
theorem prismCell_center_hasStrictSignedConeWitnesses {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) (ℓ : ℕ) {A : Set Space3}
    (hA : ∀ d : Fin 8, ∃ y ∈ A, y ∈ prismCell δ h (1 / 8) ℓ d) :
    HasStrictSignedConeWitnesses A 0 := by
  apply normalizedPrismCell_hasStrictSignedConeWitnesses hδ hδ1 hh
    (r := 0) (R := (ℓ : ℝ) + 1) (c := 0) (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) ℓ; linarith)
  · intro i
    fin_cases i <;> norm_num [prismCoordinates, normalizedPrismCell, Matrix.cons_val_two]
  · exact hA

end ParetoPeeling.Thm81
