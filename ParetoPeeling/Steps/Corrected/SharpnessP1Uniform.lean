import ParetoPeeling.Steps.Corrected.SharpnessP1NoTies

/-! # Uniform convergence for the two-chain profile -/

open Set Filter

namespace ParetoPeeling

/-- Taking minima preserves uniform convergence of real-valued functions. -/
theorem sharpnessP1_tendstoUniformlyOn_min {α : Type*} {K : Set α}
    {F G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : TendstoUniformlyOn F f atTop K)
    (hG : TendstoUniformlyOn G g atTop K) :
    TendstoUniformlyOn (fun n x => min (F n x) (G n x))
      (fun x => min (f x) (g x)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with n hFn hGn
  intro x hx
  simp only [Real.dist_eq] at hFn hGn ⊢
  exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt (hFn x hx) (hGn x hx))

/-- A finite-cloud height identity remains valid after real-valued rescaling. -/
theorem sharpnessP1_rescaledHeight_eq_min_chains
    (ψ : PlanarNorm) (n : ℕ) {A B C : Set Plane} (x : Plane)
    (hA : A.Finite) (hB : B ⊆ A) (hC : C ⊆ A)
    (hid : height ψ A x = min (longestChain B) (longestChain C)) :
    rescaledHeight ψ n A x = min
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain B).toNat : ℝ))
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain C).toNat : ℝ)) := by
  have hle : ∀ S : Set Plane, longestChain S ≤ S.encard := by
    intro S
    exact iSup_le fun _ => iSup_le fun hS => iSup_le fun _ => Set.encard_le_encard hS
  have hBfin : longestChain B ≠ ⊤ :=
    ((hle B).trans_lt (hA.subset hB).encard_lt_top).ne
  have hCfin : longestChain C ≠ ⊤ :=
    ((hle C).trans_lt (hA.subset hC).encard_lt_top).ne
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hBfin
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hCfin
  rw [← hb, ← hc] at hid ⊢
  have hmin : min (b : ℕ∞) (c : ℕ∞) = (min b c : ℕ) := by
    rcases le_total b c with h | h
    · simp [min_eq_left h, (show (b : ℕ∞) ≤ c by exact_mod_cast h)]
    · simp [min_eq_right h, (show (c : ℕ∞) ≤ b by exact_mod_cast h)]
  rw [hmin] at hid
  simp only [rescaledHeight, heightReal, hid, ENat.toNat_coe, Nat.cast_min,
    mul_min_of_nonneg _ _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- Two wall samples whose heights dominate the core chain give the local
height identity for every query in the coordinate square. -/
theorem sharpnessP1_local_height_identity_of_core
    (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D)
    {A : Set Plane} (hA : A.Finite)
    (hsub : A ⊆ sharpnessOrderHull (sharpnessSource R D))
    (hNT : ∀ x ∈ A, ∀ y ∈ A, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (bUL bLR : Plane)
    (hbUL : bUL ∈ A ∩ sharpnessWallPlus D) (hbLR : bLR ∈ A ∩ sharpnessWallMinus D)
    (hUL : longestChain (A ∩ sharpnessCore R) ≤ height ψ A bUL)
    (hLR : longestChain (A ∩ sharpnessCore R) ≤ height ψ A bLR)
    (x : Plane) (hx0 : |x 0| < 1 / 3) (hx1 : |x 1| < 1 / 3) :
    height ψ A x = min
      (longestChain (A ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1}))
      (longestChain (A ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R})) := by
  have hs := (sharpnessP1_local_cloud_sections hR hD hsub hx0 hx1).1
  have hx0' := (abs_lt.mp hx0).2
  have hx1' := (abs_lt.mp hx1).2
  have hle : longestChain (A ∩ Prop43Refutation.openLL x) ≤
      longestChain (A ∩ sharpnessCore R) := by
    rw [hs]
    apply longestChain_mono
    rintro z ⟨hzA, hz0, hz1, hz2, hz3⟩
    refine ⟨hzA, ?_⟩
    change -R ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ R
    exact ⟨le_of_lt hz0, by linarith, le_of_lt hz2, by linarith⟩
  exact sharpnessP1_local_height_identity ψ p hp hflat hfacet hR hD hA hsub hNT
    x bUL bLR hx0 hx1 hbUL hbLR ((min_le_left _ _).trans (hle.trans hUL))
    ((min_le_left _ _).trans (hle.trans hLR))

/-- The two uniform rectangular chain limits and the eventual local height
identity imply uniform convergence to the explicit profile. -/
theorem sharpnessP1_uniform_profile_of_chain_limits
    (ψ : PlanarNorm) (R : ℝ) (A : ℕ → Set Plane) (K : Set Plane)
    (hfin : ∀ᶠ n : ℕ in atTop, (A n).Finite)
    (hidentity : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K,
      height ψ (A n) x = min
        (longestChain (A n ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧
          -1 < z 1 ∧ z 1 < x 1}))
        (longestChain (A n ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧
          x 1 < z 1 ∧ z 1 < R})))
    (hsw : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (A n ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧
          -1 < z 1 ∧ z 1 < x 1})).toNat : ℝ))
      (fun x => 2 * Real.sqrt ((R + x 0) * (1 + x 1))) atTop K)
    (hne : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (A n ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧
          x 1 < z 1 ∧ z 1 < R})).toNat : ℝ))
      (fun x => 2 * Real.sqrt ((1 - x 0) * (R - x 1))) atTop K) :
    TendstoUniformlyOn (fun n => rescaledHeight ψ n (A n))
      (sharpnessLocalProfile R) atTop K := by
  have h := sharpnessP1_tendstoUniformlyOn_min hsw hne
  have hprofile : (fun x : Plane => min (2 * Real.sqrt ((R + x 0) * (1 + x 1)))
      (2 * Real.sqrt ((1 - x 0) * (R - x 1)))) = sharpnessLocalProfile R := by
    funext x
    simp only [sharpnessLocalProfile, min_comm, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hprofile] at h
  apply h.congr
  filter_upwards [hfin, hidentity] with n hn hi
  intro x hx
  exact (sharpnessP1_rescaledHeight_eq_min_chains ψ n x hn inter_subset_left
    inter_subset_left (hi x hx)).symm

end ParetoPeeling
