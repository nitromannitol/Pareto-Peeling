import ParetoPeeling.Steps.Sec3.HammersleySinkEvolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Mean comparison with a boundary sink

The empty-start particle count is bounded by the count in a sink-driven
process plus the number of sink events.
-/

open MeasureTheory

namespace ParetoPeeling

/-- The deterministic sink comparison also bounds the mean particle count,
provided the three random counts are integrable. -/
theorem integral_hammersleyEvolve_empty_card_le_sink_add_count
    {α Ω : Type} [LinearOrder α] [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → Finset α) (events : Ω → List (HammersleySinkEvent α))
    (hnd : ∀ᵐ ω ∂P, (hammersleySinkUpdates (events ω)).Nodup)
    (hfresh : ∀ᵐ ω ∂P, ∀ x ∈ hammersleySinkUpdates (events ω), x ∉ A ω)
    (hchain : Integrable (fun ω =>
      ((hammersleyEvolve ∅ (hammersleySinkUpdates (events ω))).card : ℝ)) P)
    (hsink : Integrable (fun ω => ((hammersleySinkEvolve (A ω) (events ω)).card : ℝ)) P)
    (hcount : Integrable (fun ω => (hammersleySinkCount (events ω) : ℝ)) P) :
    (∫ ω, ((hammersleyEvolve ∅ (hammersleySinkUpdates (events ω))).card : ℝ) ∂P) ≤
      (∫ ω, ((hammersleySinkEvolve (A ω) (events ω)).card : ℝ) ∂P) +
        ∫ ω, (hammersleySinkCount (events ω) : ℝ) ∂P := by
  have hle : ∀ᵐ ω ∂P,
      ((hammersleyEvolve ∅ (hammersleySinkUpdates (events ω))).card : ℝ) ≤
        ((hammersleySinkEvolve (A ω) (events ω)).card : ℝ) +
          (hammersleySinkCount (events ω) : ℝ) := by
    filter_upwards [hnd, hfresh] with ω hnd' hfresh'
    exact_mod_cast hammersleyEvolve_empty_card_le_sink_add_count (A ω) (events ω) hnd' hfresh'
  have h := integral_mono_ae hchain (hsink.add hcount) hle
  simpa only [Pi.add_apply, integral_add hsink hcount] using h

end ParetoPeeling
