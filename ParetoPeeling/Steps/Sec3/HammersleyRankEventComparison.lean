import ParetoPeeling.Steps.Sec3.HammersleyRankSinkComparison

/-! # Eventwise comparison of discrepancies

A coupled Hammersley event preserves the order of a ranked discrepancy and
an isolated discrepancy, with the rank adjusted for a removed sink.
-/

namespace ParetoPeeling

/-- The upper configuration after a coupled event. -/
noncomputable def HammersleyCoupledEvent.applyUpper {α : Type} [LinearOrder α]
    (e : HammersleyCoupledEvent α) (B : Finset α) : Finset α :=
  match e with
  | .update x => hammersleyUpdate B x
  | .sharedSink => hammersleySink B
  | .lowerSink => B

/-- The lower configuration after a coupled event. -/
noncomputable def HammersleyCoupledEvent.applyLower {α : Type} [LinearOrder α]
    (e : HammersleyCoupledEvent α) (A : Finset α) : Finset α := e.lower.apply A

/-- A coupled event preserves the order of a ranked and an isolated
surviving discrepancy. -/
theorem HammersleyCoupledEvent.rank_le_isolated {α : Type} [LinearOrder α]
    (e : HammersleyCoupledEvent α) (A B : Finset α) (hAB : A ⊆ B)
    (d c d' c' : α) (k : ℕ) (hc : c ∉ A) (hd : d ∈ B \ A) (hdc : d ≤ c)
    (hrank : ((B \ A).filter (fun y => y ≤ d)).card = k)
    (hfreshB : match e with | .update x => x ∉ B | _ => True)
    (hfreshC : match e with | .update x => x ≠ c | _ => True)
    (hc' : c' ∉ e.applyLower A)
    (heq : e.applyLower (insert c A) = insert c' (e.applyLower A))
    (hd' : d' ∈ e.applyUpper B \ e.applyLower A)
    (hrank' : ((e.applyUpper B \ e.applyLower A).filter (fun y => y ≤ d')).card =
      k + hammersleyRemovedSinkCount [e]) : d' ≤ c' := by
  cases e with
  | update x =>
    exact hammersleyUpdate_rank_le_isolated A B hAB x d c d' c' k hfreshB hfreshC hc
      hd hdc hrank hc' heq hd' (by simpa [hammersleyRemovedSinkCount, HammersleyCoupledEvent.applyUpper,
        HammersleyCoupledEvent.applyLower, HammersleyCoupledEvent.lower,
        HammersleySinkEvent.apply] using hrank')
  | sharedSink =>
    exact hammersleySink_rank_le_isolated A B hAB d c d' c' k hc hd hdc hrank hc' heq hd'
      (by simpa [hammersleyRemovedSinkCount, HammersleyCoupledEvent.applyUpper,
        HammersleyCoupledEvent.applyLower, HammersleyCoupledEvent.lower,
        HammersleySinkEvent.apply] using hrank')
  | lowerSink =>
    exact hammersleyRemovedSink_rank_le_isolated A B hAB d c d' c' k hc hd hdc hrank hc' heq hd'
      (by simpa [hammersleyRemovedSinkCount, HammersleyCoupledEvent.applyUpper,
        HammersleyCoupledEvent.applyLower, HammersleyCoupledEvent.lower,
        HammersleySinkEvent.apply] using hrank')

end ParetoPeeling
