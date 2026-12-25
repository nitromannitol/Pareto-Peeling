import ParetoPeeling.Steps.Corrected.GeneralCorollariesHull

/-! # Uniform convergence under increasing coordinates -/

open Set Filter MeasureTheory

namespace ParetoPeeling

open Lemma23Counterexample (ellOne)

/-- Uniform convergence of finite-cloud heights in increasing coordinates
transfers to the original coordinates on the corresponding domain closure. -/
theorem coordinateHomeomorph_tendstoUniformlyOn_heights (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (D : Set Plane)
    (F : ℕ → Set Plane) (hF : ∀ n, (F n).Finite) (w : Plane → ℝ)
    (hlimit : TendstoUniformlyOn
      (fun n => rescaledHeight ellOne n (coordinateHomeomorph A B '' F n))
      w atTop (closure D)) :
    TendstoUniformlyOn (fun n => rescaledHeight ellOne n (F n))
      (w ∘ coordinateHomeomorph A B) atTop (closure ((coordinateHomeomorph A B) ⁻¹' D)) := by
  let T := coordinateHomeomorph A B
  have h := hlimit.comp T
  rw [T.preimage_closure] at h
  apply h.congr
  exact Filter.Eventually.of_forall fun n x _ =>
    coordinateHomeomorph_rescaledHeight A B hA hB (F n) (hF n) n x

/-- The same transfer holds almost surely for any coupling of finite clouds. -/
theorem ae_coordinateHomeomorph_tendstoUniformlyOn_heights (A B : ℝ ≃ₜ ℝ)
    (hA : StrictMono A) (hB : StrictMono B) (D : Set Plane)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Set Plane)
    (w : Plane → ℝ) (hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite)
    (hlimit : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n => rescaledHeight ellOne n (coordinateHomeomorph A B '' X n ω))
      w atTop (closure D)) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight ellOne n (X n ω))
      (w ∘ coordinateHomeomorph A B) atTop (closure ((coordinateHomeomorph A B) ⁻¹' D)) := by
  filter_upwards [hfin, hlimit] with ω hω hlim
  exact coordinateHomeomorph_tendstoUniformlyOn_heights A B hA hB D (fun n => X n ω) hω w hlim

end ParetoPeeling
