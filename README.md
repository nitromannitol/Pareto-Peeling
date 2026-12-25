# Hamilton–Jacobi scaling limits of Pareto peeling in 2D

[![CI](https://github.com/nitromannitol/Pareto-Peeling/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Pareto-Peeling/actions/workflows/build.yml)
[![Comparator](https://github.com/nitromannitol/Pareto-Peeling/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Pareto-Peeling/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee and Peter Morfe,
> [*Hamilton–Jacobi scaling limits of Pareto peeling in 2D*](https://arxiv.org/abs/2110.06016),
> Probability Theory and Related Fields 188 (2024), 235–307,
> [doi:10.1007/s00440-023-01234-4](https://doi.org/10.1007/s00440-023-01234-4).

Take random points in a planar domain, form their Pareto hull for a norm, remove the points outside its interior, and repeat.
For a norm whose unit sphere contains a segment, and for suitable domains, the number of hulls around a point, divided by the square root of the intensity, converges almost surely and uniformly.
Theorem 1.1 of the paper requires a small correction, and Lean proves the corrected version.
The repository treats all 50 numbered results of the paper: 42 are proved as printed and 8 in a corrected form.
No theorem below depends on an unproved assumption.

## The paper

Let `φ` be a norm on `ℝ²` and `A` a set of points. The *Pareto hull* `P(A)` is the set of points `x` that no other point improves on.
Precisely, for each `y ≠ x` there is `a ∈ A` with `φ(a − x) < φ(a − y)`.

*Peeling* repeats this operation. Put `E₁(A) = P(A)` and `E_{k+1}(A) = P(A ∩ int E_k(A))`.
The *height* `u_A(x)` is the number of `k ≥ 1` with `x ∈ int E_k(A)`.

Let `U ⊂ ℝ²` be open and bounded, and let `f` be a density on `U`.
For each `n` let `X_n` be a Poisson point process with intensity `n f` in `U`.
The *rescaled height* is `ū_n(x) = n^{-1/2} u_{X_n}(x)`. The processes for different `n` may be coupled in any way.

Four notions enter the theorem.

- **Facets.** The main assumption on `φ` is that the unit sphere `{φ = 1}` contains a segment with two different ends.
  Let `N*` be the set of corners of the dual unit sphere. Each `p ∈ N*` corresponds to a maximal segment of `{φ = 1}`.
  The cone over this segment is spanned by unit vectors `v_p` and `−w_p`, with `w_p × v_p > 0`.
  The *flat cone* `Q_p` is spanned by `w_p` and `v_p`.
- **The Hamiltonian.** `H_φ(ξ)` is the larger of `0` and the supremum over `p ∈ N*` of `⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p|`.
  For the `ℓ¹` norm it is `|ξ₁ ξ₂|`.
- **Pareto efficient.** `U` is Pareto efficient if the interior of the Pareto hull of its closure is `U`.
- **Compatible.** `U` is compatible with `φ` if each boundary point `x₀` has a convex cone `Q` with two properties.
  The cone `Q` contains some `Q_p`, and `x₀ + Q` meets the closure of `U` only in the boundary of `U`.

### Theorem 1.1, corrected

The paper identifies the limit as the unique viscosity solution of `H_φ(Du) = f` in `U` with `u = 0` on the boundary.
This form holds in several classes, which are [listed below](#where-the-printed-form-holds), but not for all norms, domains and densities of the theorem.
The correction changes the description of the limit. The hypotheses and the convergence stay the same.

A function `b` on `ℝ²` has the *finite-witness property* if the following holds for every nonempty finite set `F ⊂ ℝ²`.
For every point `x` in the interior of `P(F)` there is a point `z ∈ F` with `b(z) ≤ b(x)`.

A *peeling supersolution* for `(φ, U, f)` is a function `b : ℝ² → ℝ` with these properties:

- it is bounded, nonnegative and lower semicontinuous, and it is `0` outside `U`;
- it is a viscosity supersolution of `H_φ(Db) = f` in `U`: if a smooth `ψ` touches `b` from below at `x₀ ∈ U`,
  then `H_φ(Dψ(x₀)) ≥ f(x₀)`;
- it has the finite-witness property.

**Theorem 1.1 (corrected).** Suppose that

1. `φ` is a norm on `ℝ²` whose unit sphere contains a segment with two different ends;
2. `U ⊂ ℝ²` is open, bounded, Pareto efficient for `φ`, and compatible with `φ`;
3. `f` is continuous, positive and bounded above on `U`.

Then there is a least peeling supersolution `V` for `(φ, U, f)`: `V` is a peeling supersolution, and `V ≤ b` for every peeling supersolution `b`.
The function `V` is continuous on `ℝ²` and positive in `U`.
If `X_n` is a Poisson point process with intensity `n f` in `U` for each `n`, all on one probability space, then almost surely
`ū_n → V` uniformly on the closure of `U`.

In Lean this is [`Thm11GeneralStmt`](ParetoPeeling/Statements/Thm11General.lean), proved by `thm11General_unconditional`:

```lean
def Thm11GeneralStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    ∃ V : Plane → ℝ, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b : Plane → ℝ, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) V atTop (closure U)
```

The last sentence of the printed theorem is proved as printed. `H_φ` is finite, nonnegative and continuous, depends only on the unit ball, and is neither
convex nor coercive (`thm11Hamiltonian_final`).

### Where the printed form holds

In each of these classes the equation `H_φ(Du) = f` with zero boundary values has a unique viscosity solution.
Almost surely `ū_n` converges to it uniformly on the closure of `U`.
The hypotheses of the corrected theorem are assumed, or follow from the description of the class.
The letters are used in the Lean comments and do not occur in the paper.

| | Class | Lean theorem |
|---|---|---|
| Q | A Dirichlet solution exists whose sets `{u ≥ t}`, `t > 0`, are convex. | `thm11QuasiconcaveIdentified_unconditional` |
| I | As Q, for a solution that is also locally semiconcave. | `thm11Identified_unconditional` |
| H | `N* = {p, −p}`: the unit sphere has one opposite pair of maximal segments. `U` and `f` are arbitrary. | `thm11OnePair_unconditional` |
| A | `U` is nonempty and convex, and `f` is constant on `U`. The solution is given by a formula (`thm11ConstantConvexFormula_final`). | `thm11ConstantConvex_unconditional` |
| R | `U` is nonempty and convex, and `f^{-1/2}` is convex on `U`. | `thm11InverseRootConvex_unconditional` |
| J | `U` is nonempty and convex, and `f = F ∘ V₁`, where `V₁` is the solution for density `1` and `F` is continuous, positive and bounded on `(0, max V₁]`. | `thm11LevelDensity_unconditional` |
| B | `φ` is the `ℓ¹` norm, `U` is open and nonempty, `f(x) = c α(x₁) β(x₂)` with `c > 0` and `α`, `β` continuous, positive and bounded above on bounded open intervals that contain the projections of `U`, and `U` becomes convex when each coordinate is replaced by the integral of its factor. | `thm11ProductDensity_unconditional`, `thm11ProductDensityLocal_unconditional` |

Whenever the printed conclusion holds, its solution equals the least supersolution `V` on the closure of `U`
(`least_supersolution_eqOn_of_dirichlet_convergence_unconditional`).

Among norms, class H is the largest for which the printed form always holds.

- **K** (`thm11SharpnessK_unconditional`). For a norm whose unit sphere contains a segment, the printed form holds for all `U` and `f` satisfying hypotheses 2 and 3 exactly when
  there is one opposite pair of maximal segments. If there are two pairs, it fails for some parallelogram with a smooth positive density.
- **L** (`thm11SharpnessL_unconditional`). If there are two pairs, it also fails for constant density on some connected domain that is not convex.

An explicit example, with the `ℓ¹` norm on the square `(−20, 20)²`, is `thm11_false_unconditional`.

## The main theorems in Lean

The theorems in the table have no hypothesis beyond those in their statements. The files are in [`ParetoPeeling/Assembly`](ParetoPeeling/Assembly).

| Paper | Lean theorem | How to read it |
|---|---|---|
| Theorem 1.1, corrected | `thm11General_unconditional` | The heights converge to the least peeling supersolution. |
| Theorem 1.1, last sentence | `thm11Hamiltonian_final` | The properties of `H_φ`. |
| Corollary 1.1 | `cor11_unconditional` | If the unit ball is strictly convex, then almost surely `ū_n → ∞` uniformly on compact subsets of `U`. |
| Corollary 1.2 | `cor12_unconditional` | There are a norm with a segment in its unit sphere and a Pareto efficient `U`, not compatible with it, for which almost surely `ū_n` has no uniform limit that is continuous on the closure of `U`. The proof takes `max(√2 \|x₁\|, ‖x‖₂)` and `(−1, 1)²`. |
| Corollary 1.3, corrected | `cor13Corrected_of_conclusion_final` | Convergence of the hulls in the Hausdorff metric, wherever the printed form of 1.1 holds, at the levels `t` described under Corrections. |
| Theorem 8.1, corrected | `HigherDim.thm81Replacement_unconditional` | The analogue of Theorem 1.1 for the `ℓ^∞` norm in dimension `d ≥ 2`, with intensity `n` and no compatibility assumption. |

The last theorem is in [`ReplacementFinal.lean`](ParetoPeeling/Proofs/Thm81/ReplacementFinal.lean).
In Lean, `PlanarNorm` is a norm on the plane, `paretoHull`, `peel`, `height` and `rescaledHeight` are the objects defined above, and
`IsPoissonPointProcess` gives independent Poisson counts on disjoint sets. The basic definitions are in [`ParetoPeeling/Defs`](ParetoPeeling/Defs); the finite-witness property and the peeling supersolution are in [`Thm11General.lean`](ParetoPeeling/Statements/Thm11General.lean).

## Corrections

The numbering is that of arXiv version 3. Each row gives a printed statement, what Lean proves in its place, and the Lean names.
Where the printed statement fails in general, the counterexample is a Lean theorem, and it is named.

| Printed statement | What is proved | Lean |
|---|---|---|
| **Theorem 1.1.** The heights converge to the unique viscosity solution of `H_φ(Du) = f` with zero boundary values. | They converge to the least peeling supersolution. The printed description of the limit holds in the classes above. Counterexample to the general form: `ℓ¹` norm, `U = (−20, 20)²`, a continuous positive density. | `thm11General_unconditional`; `thm11_false_unconditional` |
| **Corollary 1.3.** For each `t > 0` the hulls `E_{⌊√n t⌋}` converge to the level set `E_t` of the solution. | The printed form of 1.1 must hold for `(φ, U, f)`, and `t` must be a level with `closure {u > t} = {x ∈ closure U : u(x) ≥ t}`. One event of probability one serves all these levels. | `cor13Corrected_of_conclusion_final`; classes Q, I, A, H: `cor13CorrectedWith_quasiconcave_unconditional`, `cor13CorrectedWith_identified_unconditional`, `cor13CorrectedFor_constantConvex_unconditional`, `cor13CorrectedFor_onePair_unconditional`; `cor13_false_unconditional` |
| **Lemma 2.3.** For a finite set, a bijective linear map `L` carries the interior of the hull for `φ` to the interior of the hull for `φ ∘ L`. | The norm of the image is `φ ∘ L⁻¹`. Counterexample to the printed form: `ℓ¹` norm, `L(x) = (2x₁ − x₂, x₁ + 2x₂)`, the four points `(±1, ±2)`. | `lemma23_final`; `lemma23Printed_false` |
| **Corollary 2.3.** The same for heights. | The same change, `φ ∘ L⁻¹`. | `cor23_final`; `cor23Printed_false` |
| **Section 3, two displayed identities** for the depth in nondominated sorting: it equals the longest chain below the point, for the coordinate order and for the order of a cone. | The depth is at most the longest chain, which is what the proofs use. Equality can fail when two points share a coordinate: `{(0,0), (1,0)}` seen from `(2,1)` has depth 1 and a chain of length 2. This example is not a Lean theorem. | `qndsDepth_le_qLongestChain` |
| **Lemma 4.3.** Near a boundary point the heights are at most a constant times `√(δn)`, for all `δ ∈ (0, 1)` and all `n ≥ n₀`. | The threshold `n₀` depends on `δ`. The second claim, that both half-relaxed limits vanish on the boundary, is unchanged. Counterexample to one threshold: `ℓ¹` norm, `(−1, 1)²`, density 1. | `lemma43Corrected_unconditional`; `lemma43Printed_false` |
| **Proposition 4.3.** The upper half-relaxed limit `u*` is a subsolution in `U`. | The subsolution inequality holds at each touching point `x₀` where `u* < u*(x₀)` on `(x₀ − Q_p) \ {x₀}` for every `p` with `⟨Dψ(x₀), v_p⟩ > 0` and `⟨Dψ(x₀), w_p⟩ > 0`. | `prop43Conditional_unconditional`; `prop43_false_unconditional` |
| **Lemma 6.3.** Under the hypotheses of the lemma, `u_A(z)` plus the longest weak chain in the closed rectangle from `z` to `x` is at most `u_A(x)`. | The same bound for strict chains in the open rectangle. | `lemma63Corrected_final`; `lemma63Printed_false`, `lemma63Printed_conclusion_false` |
| **Theorem 8.1.** For the `ℓ^∞` norm in `ℝ^d` the heights converge to the unique viscosity solution for a product Hamiltonian with a constant `c_d`. | For `d ≥ 2` the Hamiltonian is the one defined by longest chains in the `2d` cones, and the limit is the least peeling supersolution. See below. | `HigherDim.thm81Replacement_unconditional`; `thm81_false` |

Two more statements are proved as printed, and also in a stronger form that later proofs need.

- **Lemma 2.2** (`lemma22_final`) uses the angle `(π − arcsin(w_p × v_p))/2`. The sharper angle `(π − arccos⟨w_p, v_p⟩)/2` is in `lemma22Corrected_final`.
- **Lemma 3.1** (`lemma31_final`) is printed for finite sets `A`, where both sides are almost surely zero.
  `lemma31Corrected_final` treats all Borel sets, with the intensity evaluated at the inverse image `|v × w| g(z₁ w + z₂ v)`.

**Theorem 8.1, corrected.** Let `d ≥ 2`. The `ℓ^∞` norm has `2d` cones, one for each signed coordinate direction.
For a cone `K` and `q` in its interior, consider the longest chain, in the order of `K`, among Poisson points of intensity 1 between `0` and `Tq`.
Its mean divided by `T` has a limit `g_K(q)` as `T → ∞`. The function `g_K` extends continuously to `K`, is positive in the interior and zero on the boundary.
Put `h_K(p) = inf ⟨p, q⟩ / g_K(q)` over `q` in the interior of `K` if `⟨p, ·⟩ ≥ 0` on `K`, and `h_K(p) = 0` otherwise.
The Hamiltonian is the maximum of `h_K(p)^d` over the `2d` cones. It is continuous, nonnegative, even and homogeneous of degree `d`.
Let `U ⊂ ℝ^d` be open, bounded and Pareto efficient, and let `X_n` be a Poisson process with intensity `n` in `U`.
Then almost surely `n^{-1/d} u_{X_n}` converges uniformly on the closure of `U` to the least peeling supersolution with right side `1`.
The limit is continuous, and positive in `U`. The exact statement is [`Thm81ReplacementStmt`](ParetoPeeling/Statements/Thm81Replacement.lean).

Two printed proofs are replaced as well. The printed proof of Corollary 1.1 applies Proposition 4.4, whose hypothesis is not met there, and Lean gives another proof.
The proof of Corollary 1.2 does not use Proposition 4.3.

## All numbered results

Theorems and lemmas share one counter in the paper, so there is no Lemma 2.1. Section 5 has no numbered result.
These names are in [`Main.lean`](ParetoPeeling/Assembly/Main.lean) and [`Unconditional.lean`](ParetoPeeling/Assembly/Unconditional.lean).
"Corrected" refers to the table above.

| Section | Proved as printed | Corrected |
|---|---|---|
| 1 | Corollary 1.1 `cor11_unconditional`, 1.2 `cor12_unconditional` | Theorem 1.1, Corollary 1.3 |
| 2 | Propositions 2.1–2.6 `prop21_final`, `prop22_final`, `prop23_final`, `prop24_final`, `prop25_final`, `prop26_final`; Theorem 2.1 `thm21_final`; Corollaries 2.1, 2.2 `cor21_final`, `cor22_final`; Lemma 2.2 `lemma22_final` | Lemma 2.3, Corollary 2.3 |
| 3 | Propositions 3.1, 3.2 `prop31_unconditional`, `prop32_unconditional`; Lemma 3.1 `lemma31_final` | |
| 4 | Propositions 4.1, 4.2, 4.4, 4.5, 4.6 `prop41_final`, `prop42_final`, `prop44_unconditional`, `prop45_final`, `prop46_final`; Lemmas 4.1, 4.2, 4.4 `lemma41_final`, `lemma42_unconditional`, `lemma44_final` | Lemma 4.3, Proposition 4.3 |
| 6 | Proposition 6.1 `prop61_unconditional`; Lemmas 6.1, 6.2 `lemma61_final`, `lemma62_final` | Lemma 6.3 |
| 7 | Propositions 7.1–7.6 `prop71_final`, `prop72_final`, `prop73_final`, `prop74_final`, `prop75_final`, `prop76_final`; Lemmas 7.1–7.9 `lemma71_final`, `lemma72_final`, `lemma73_final`, `lemma74_final`, `lemma75_final`, `lemma76_final`, `lemma77_final`, `lemma78_final`, `lemma79_final` | |
| 8 | Theorem 8.2 `thm82_final` | Theorem 8.1 |

Three results that the paper cites, or that a proof needs, are also proved here:

- the law of large numbers for the longest chain of Poisson points in a rectangle, with constant 2 (`longestChainBoxInput_holds`);
- Talagrand's concentration inequality for product spaces (`HigherDim.talagrandProductConcentrationInput_holds`);
- the existence of the Poisson processes (`poissonExistence`).

## Scope

- Conjecture 8.1 of the paper is a conjecture and has no Lean statement.
- For Corollary 1.3, Lean proves that `u(x) − t` is a viscosity solution of the level-set equation, that the evolution starts from `U`, and that its level sets have empty interior.
  The paper cites Barles and Souganidis for the fact that these properties single out the generalized evolution. This fact is not formalized.
- Some statements of Section 3 without a number are not formalized: the remark on the lower semicontinuous envelope of the depth, and
  the dynamic programming identities for nondominated sorting. The same holds for the versions of Propositions 3.1 and 3.2 for a general cone,
  and for the example of `ℓ¹` peeling in a quadrant.
- Corollaries 1.1 and 1.2 are printed without a probability. In Lean they hold almost surely.

## Checking the proofs

- **CI** ([`build.yml`](.github/workflows/build.yml)) builds the library, fails on a warning or a `sorry`, and prints the axioms of the theorems listed in
  [`Audit.lean`](ParetoPeeling/Assembly/Audit.lean). Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- **Comparator** ([`comparator.yml`](.github/workflows/comparator.yml)) checks the statements separately from the library.
  [`Challenge.lean`](ParetoPeelingAudit/LimitShapes/Challenge.lean) and its vocabulary files import only Mathlib. They state the corrected Theorem 1.1, Corollaries 1.1 and 1.2,
  the corrected Corollary 1.3, and the corrected Theorem 8.1. Each statement ends in `sorry` on purpose.
  [`Solution.lean`](ParetoPeelingAudit/LimitShapes/Solution.lean) proves the same statements from the library.
  The [comparator](https://github.com/leanprover/comparator) confirms that the statements and definitions agree, and replays the proofs in the Lean kernel and in the independent
  kernel [nanoda](https://github.com/ammkrn/nanoda_lib).

For these statements, a reader who trusts these checks needs to read only the challenge and its vocabulary files.

## Building

The Lean version is fixed in [`lean-toolchain`](lean-toolchain), and the versions of Mathlib and of
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) in [`lakefile.lean`](lakefile.lean).

```bash
lake exe cache get
lake build
lake env lean ParetoPeeling/Assembly/Audit.lean
```

## Repository layout

| Folder | Contents |
|---|---|
| [`ParetoPeeling/Defs`](ParetoPeeling/Defs) | definitions: norms, hulls, heights, Poisson processes, viscosity solutions |
| [`ParetoPeeling/Statements`](ParetoPeeling/Statements) | the statements, section by section, and the corrected ones (those of the corrected Corollary 1.3 and Proposition 4.3 are in `Steps`) |
| [`ParetoPeeling/Infra`](ParetoPeeling/Infra) | general lemmas: norm geometry, Pareto hulls, comparison, half-relaxed limits |
| [`ParetoPeeling/Steps`](ParetoPeeling/Steps), [`ParetoPeeling/Proofs`](ParetoPeeling/Proofs) | intermediate steps and the proofs, by section |
| [`ParetoPeeling/External`](ParetoPeeling/External) | statements of the two results from the literature that are proved here |
| [`ParetoPeeling/Assembly`](ParetoPeeling/Assembly) | the final theorems and the axiom audit |
| [`ParetoPeelingAudit`](ParetoPeelingAudit) | the challenge and the solution for the comparator |

Theorems whose names end in `V2` are the same theorems with `v_p` and `w_p` defined only at the corners `p` of the dual ball; the two forms are equivalent.

## How this was built

AI agents directed by Ahmed Bou-Rabee wrote the Lean statements and proofs, and the Lean kernel checks every proof in this repository.

## Authors and citation

The paper is by Ahmed Bou-Rabee and Peter Morfe. The Lean code is by Ahmed Bou-Rabee.
To cite the formalization, use [`CITATION.cff`](CITATION.cff).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
