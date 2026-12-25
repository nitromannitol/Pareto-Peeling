import ParetoPeeling.Steps.Corrected.SharpnessDomain

/-! # Connectedness of strict order hulls -/

open Set

namespace ParetoPeeling

/-- Every interior point of a source has strict northeast and southwest
source witnesses. -/
theorem interior_subset_sharpnessOrderHull (K : Set Plane) :
    interior K ⊆ sharpnessOrderHull K := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let a := pt (x 0 - ε / 4) (x 1 - ε / 4)
  let b := pt (x 0 + ε / 4) (x 1 + ε / 4)
  have hdist (z : Plane) (hz0 : |z 0 - x 0| ≤ ε / 4)
      (hz1 : |z 1 - x 1| ≤ ε / 4) : z ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hn := norm_le_abs_coord_add_abs_coord (z - x)
    simp only [PiLp.sub_apply] at hn
    linarith
  refine ⟨⟨a, hdist a ?_ ?_, ?_, ?_⟩, ⟨b, hdist b ?_ ?_, ?_, ?_⟩⟩
  all_goals simp only [a, b, pt_zero, pt_one]
  all_goals first | (rw [abs_le]; constructor <;> linarith) | linarith

/-- If a preconnected subset of the hull is dense in the source, the hull is
preconnected. Each hull point joins that subset along an order segment. -/
theorem sharpnessOrderHull_isPreconnected_of_dense {K O : Set Plane}
    (hO : IsPreconnected O) (hne : O.Nonempty) (hOK : O ⊆ K)
    (hsub : O ⊆ sharpnessOrderHull K) (hdense : K ⊆ closure O) :
    IsPreconnected (sharpnessOrderHull K) := by
  obtain ⟨c, hc⟩ := hne
  apply isPreconnected_of_forall c
  intro x hx
  obtain ⟨⟨u, hu, hu0, hu1⟩, ⟨b, hb, hb0, hb1⟩⟩ := hx
  have hcoord (i : Fin 2) : Continuous fun z : Plane => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
  let Q : Set Plane := {z | z 0 < x 0 ∧ z 1 < x 1}
  have hQ : IsOpen Q := (isOpen_lt (hcoord 0) continuous_const).inter
    (isOpen_lt (hcoord 1) continuous_const)
  obtain ⟨a, haQ, haO⟩ := mem_closure_iff.mp (hdense hu) Q hQ ⟨hu0, hu1⟩
  have hseg : segment ℝ a x ⊆ sharpnessOrderHull K := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    by_cases ht : t = 0
    · simpa [ht] using hsub haO
    · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have hq0 : a 0 < x 0 := haQ.1
      have hq1 : a 1 < x 1 := haQ.2
      have hp0 : 0 < t * (x 0 - a 0) := mul_pos htp (sub_pos.mpr hq0)
      have hp1 : 0 < t * (x 1 - a 1) := mul_pos htp (sub_pos.mpr hq1)
      have hn0 : 0 ≤ (1 - t) * (x 0 - a 0) :=
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hq0.le)
      have hn1 : 0 ≤ (1 - t) * (x 1 - a 1) :=
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hq1.le)
      refine ⟨⟨a, ?_, ?_, ?_⟩, ⟨b, hb, ?_, ?_⟩⟩
      · exact hOK haO
      all_goals simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      all_goals nlinarith
  refine ⟨O ∪ segment ℝ a x, union_subset hsub hseg, Or.inl hc,
    Or.inr (right_mem_segment ℝ a x), ?_⟩
  exact hO.union a haO (left_mem_segment ℝ a x) (convex_segment (𝕜 := ℝ) a x).isPreconnected

/-- It is enough to find a connected dense subset inside the source interior. -/
theorem sharpnessOrderHull_isConnected_of_dense_interior {K O : Set Plane}
    (hconn : IsConnected O) (hO : O ⊆ interior K) (hdense : K ⊆ closure O) :
    IsConnected (sharpnessOrderHull K) := by
  have hsub := hO.trans (interior_subset_sharpnessOrderHull K)
  exact ⟨hconn.nonempty.mono hsub,
    sharpnessOrderHull_isPreconnected_of_dense hconn.isPreconnected hconn.nonempty
      (hO.trans interior_subset) hsub hdense⟩

/-- A connected dense interior makes the strict order hull connected. -/
theorem sharpnessOrderHull_isConnected_of_interior {K : Set Plane}
    (hconn : IsConnected (interior K)) (hdense : K ⊆ closure (interior K)) :
    IsConnected (sharpnessOrderHull K) := by
  have hsub := interior_subset_sharpnessOrderHull K
  exact ⟨hconn.nonempty.mono hsub,
    sharpnessOrderHull_isPreconnected_of_dense hconn.isPreconnected hconn.nonempty
      interior_subset hsub hdense⟩

end ParetoPeeling
