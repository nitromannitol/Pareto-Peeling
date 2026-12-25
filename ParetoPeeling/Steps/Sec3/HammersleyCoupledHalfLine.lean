import ParetoPeeling.Steps.Sec3.HammersleyCoupledSpaceTime

/-! # Half-line limits of coupled Hammersley clouds

Consistent finite-cutoff lower and upper evolutions define nested
left-locally-finite particle configurations on the half-line.
-/

namespace ParetoPeeling

/-- The set determined by consistent nonnegative spatial truncations. -/
def hammersleyTruncationLimit (F : ℝ → Finset ℝ) : Set ℝ :=
  {x | x ∈ F (max 0 x)}

/-- A consistent family of bounded truncations agrees with its limit on
every nonnegative left ray. -/
theorem hammersleyTruncationLimit_inter_Iic (F : ℝ → Finset ℝ)
    (hbound : ∀ r x, x ∈ F r → x ≤ r)
    (hconsistent : ∀ r s, 0 ≤ r → r ≤ s → (F s).filter (fun x => x ≤ r) = F r)
    {r : ℝ} (hr : 0 ≤ r) :
    hammersleyTruncationLimit F ∩ Set.Iic r = (F r : Set ℝ) := by
  classical
  ext x
  simp only [hammersleyTruncationLimit, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_Iic, Finset.mem_coe]
  constructor
  · rintro ⟨hx, hxr⟩
    have hmax : max 0 x ≤ r := max_le hr hxr
    have h := hconsistent (max 0 x) r (le_max_left 0 x) hmax
    have hx' : x ∈ (F r).filter (fun y => y ≤ max 0 x) := by rw [h]; exact hx
    exact (Finset.mem_filter.mp hx').1
  · intro hx
    have hxr := hbound r x hx
    have hmax : max 0 x ≤ r := max_le hr hxr
    have h := hconsistent (max 0 x) r (le_max_left 0 x) hmax
    refine ⟨?_, hxr⟩
    rw [← h]
    exact Finset.mem_filter.mpr ⟨hx, le_max_right 0 x⟩

/-- A consistent family of finite truncations has a left-locally-finite limit. -/
theorem hammersleyTruncationLimit_leftFinite (F : ℝ → Finset ℝ)
    (hbound : ∀ r x, x ∈ F r → x ≤ r)
    (hconsistent : ∀ r s, 0 ≤ r → r ≤ s → (F s).filter (fun x => x ≤ r) = F r) :
    HammersleyLeftFinite (hammersleyTruncationLimit F) := by
  intro r
  by_cases hr : 0 ≤ r
  · rw [hammersleyTruncationLimit_inter_Iic F hbound hconsistent hr]
    exact (F r).finite_toSet
  · apply (F 0).finite_toSet.subset
    rw [← hammersleyTruncationLimit_inter_Iic F hbound hconsistent le_rfl]
    exact Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr (le_of_not_ge hr))

/-- The lower half-line evolution driven by a common coupled cloud. -/
noncomputable def hammersleyCoupledHalfLineLower {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) : Set ℝ :=
  hammersleyTruncationLimit (hammersleyCoupledCloudLower A hA E hE hties)

/-- The upper half-line evolution, using the thinned sink cloud. -/
noncomputable def hammersleyCoupledHalfLineUpper {α : Type} [LinearOrder α]
    (B : Set ℝ) (hB : HammersleyLeftFinite B) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) : Set ℝ :=
  hammersleyTruncationLimit (hammersleyCoupledCloudUpper B hB E hE hties)

/-- The lower half-line evolution agrees with each finite truncation. -/
theorem hammersleyCoupledHalfLineLower_inter_Iic {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) {r : ℝ} (hr : 0 ≤ r) :
    hammersleyCoupledHalfLineLower A hA E hE hties ∩ Set.Iic r =
      (hammersleyCoupledCloudLower A hA E hE hties r : Set ℝ) :=
  hammersleyTruncationLimit_inter_Iic _
    (fun r => hammersleyCoupledCloudLower_le A hA E hE hties r)
    (fun _ _ => hammersleyCoupledCloudLower_filter A hA E hE hties) hr

/-- The upper half-line evolution agrees with each finite truncation. -/
theorem hammersleyCoupledHalfLineUpper_inter_Iic {α : Type} [LinearOrder α]
    (B : Set ℝ) (hB : HammersleyLeftFinite B) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) {r : ℝ} (hr : 0 ≤ r) :
    hammersleyCoupledHalfLineUpper B hB E hE hties ∩ Set.Iic r =
      (hammersleyCoupledCloudUpper B hB E hE hties r : Set ℝ) :=
  hammersleyTruncationLimit_inter_Iic _
    (fun r => hammersleyCoupledCloudUpper_le B hB E hE hties r)
    (fun _ _ => hammersleyCoupledCloudUpper_filter B hB E hE hties) hr

/-- Both coupled half-line configurations are left locally finite. -/
theorem hammersleyCoupledHalfLine_leftFinite {α : Type} [LinearOrder α]
    (A B : Set ℝ) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B)
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) :
    HammersleyLeftFinite (hammersleyCoupledHalfLineLower A hA E hE hties) ∧
      HammersleyLeftFinite (hammersleyCoupledHalfLineUpper B hB E hE hties) := by
  constructor
  · exact hammersleyTruncationLimit_leftFinite _
      (fun r => hammersleyCoupledCloudLower_le A hA E hE hties r)
      (fun _ _ => hammersleyCoupledCloudLower_filter A hA E hE hties)
  · exact hammersleyTruncationLimit_leftFinite _
      (fun r => hammersleyCoupledCloudUpper_le B hB E hE hties r)
      (fun _ _ => hammersleyCoupledCloudUpper_filter B hB E hE hties)

/-- Nested initial configurations remain nested under the coupled half-line
evolution. -/
theorem hammersleyCoupledHalfLine_mono {α : Type} [LinearOrder α]
    (A B : Set ℝ) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B) (hAB : A ⊆ B)
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) :
    hammersleyCoupledHalfLineLower A hA E hE hties ⊆
      hammersleyCoupledHalfLineUpper B hB E hE hties := by
  intro x hx
  exact hammersleyCoupledCloud_mono A B hA hB hAB E hE hties (max 0 x) hx

end ParetoPeeling
