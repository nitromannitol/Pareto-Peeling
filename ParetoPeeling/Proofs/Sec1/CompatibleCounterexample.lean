import ParetoPeeling.Steps.Sec1.Cor12Super
import ParetoPeeling.Steps.Sec4.Prop44
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution
import ParetoPeeling.Proofs.Sec6.ConeReduction
import ParetoPeeling.Proofs.Sec7.PlanarGrowth
import ParetoPeeling.Proofs.Sec7.DualTwo
import ParetoPeeling.Proofs.Sec7.ReducedGrowth
import ParetoPeeling.Proofs.Sec7.Nonzero

/-!
# Corollary 1.2 from the literature input alone

Corollary 1.2 (`cor:compatible-counterexample`)
from `LongestChainBoxInput` (Calder 2016, Theorem 3) alone, through Proposition 4.4 (Proposition 6.1 and
Lemmas 7.1, 7.2 attained form, 7.3) and `cor12_of_prop44`. The printed proof also uses Proposition 4.3, which
is false in general; this route avoids Proposition 4.3: only the supersolution property of a
uniform limit is used, against the subsolutions `w_N` of the proof of Proposition 4.6 and the
comparison principle, Lemma 4.4.
-/

namespace ParetoPeeling

universe u

/-- **Corollary 1.2** (`cor:compatible-counterexample`):
from `LongestChainBoxInput` alone. Avoids Proposition 4.3 (false in general): Proposition 4.4 makes
a continuous uniform limit `ū` a viscosity supersolution of `H̄_φ(Dū) ≥ 1` in `U = (-1, 1)²` with `ū = 0` on `∂U`,
which the comparison with the subsolutions `w_N` of Proposition 4.6 excludes. -/
theorem cor12 (hI : LongestChainBoxInput) : Cor12CompatibleCounterexampleStmt.{u} :=
  cor12_of_prop44
    (prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21) (lemma72Exists lemma76) lemma73)

end ParetoPeeling
