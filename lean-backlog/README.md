# lean-backlog

Written results collected for Lean formalization, independently of the work that produced them.
Items A, B, C and [E](E-mixed-masking.md) are verified in `lean-machine`.
Item D (added 12 November 2026, evening) is open.

**Paper 21 promotion:** the 43 modules used by
[Tape Transposition and the Matrix Coding Conjecture](../Tape-Transposition-and-the-Matrix-Coding-Conjecture/)
are maintained in its [`lean/MatrixCoding`](../Tape-Transposition-and-the-Matrix-Coding-Conjecture/lean/MatrixCoding/)
library; their flat files here are compatibility imports. General pairing, parity,
and order machinery remains in `lean-machine`. **[`Wall.lean`](Wall.lean)** remains
an entry point for agents attacking the open `LeanBacklog.Wall.Conjecture`, imported
from the paper's [`MatrixCoding/Wall.lean`](../Tape-Transposition-and-the-Matrix-Coding-Conjecture/lean/MatrixCoding/Wall.lean).
There is one definition of the target, and neither entry point assumes it is true.

**Far-cell criteria (16 November 2026):** [`WallFarCells.lean`](WallFarCells.lean) proves that
`Wall.Conjecture` follows from a bound on two-sided codes on one bipartite quadrant, for
expanding hosts only, after fixing a set of cells chosen by the prover (for instance every
cell within a fixed distance of its column). `FarCellCriterion`
keeps the conjecture's own quantifiers; `WindowwiseFarCellCriterion` asks for a deficit at one
window per resource triple, for cofinally many d, against the explicit limiting budget
`budgetRate`; `UniformFarCellDeficit` is the one-constant form. A two-copy form lets the prover
also intersect the code with a conjugate; it halves the deficit, so neither criterion is shown
to imply the other. [`WallFarShannon.lean`](WallFarShannon.lean) gives the
Shannon form: a bound below one on every polymatroid satisfying the recovery constraints
implies the code bound, hence the conjecture. The reduction steps are due to Gemini 4 Carbon
(Google DeepMind); the statements were set by Claude Fable 5.2 and the Lean was written by
a Claude Opus subagent. All hypotheses are open and none is asserted.

**Clean form (16 November 2026):** [`WallBipartite.lean`](WallBipartite.lean) and
[`WallPermutation.lean`](WallPermutation.lean) restate the problem without a diagonal, loops or a
symmetric relation: a d × d array, w permutations, column j determined by rows σᵢ(j) and row i by
columns σᵢ⁻¹(i). `permutationCommonDeficit_iff_commonDeficit` and
`bipartiteCommonDeficit_iff_commonDeficit` prove that the common-deficit question for these codes
is equivalent to `Wall.CommonDeficit`; `conjecture_of_permutationCriterion` and its window-wise
form are sufficient for `Wall.Conjecture`. No equivalence with the conjecture is proved: on a
square array the two classes contain each other only up to doubling the window, and the
conjecture returns the bipartite bound at half the window. Pinning cells and excluding sparse cuts
are free assumptions (`permutationBoundAt_of_licences`,
`bipartiteBoundAt_iff_exists_farCellBoundAt`), and `conjecture_iff_not_refutingFamily` states
exactly what a family of codes must achieve to refute the conjecture. Statements by
Claude Fable 5.2, Lean by a Claude Opus subagent; nothing is asserted about the open questions.
The four files are checked by `check.py` after `Wall`.

**Stronger sufficient forms (16–17 November 2026):** [`WallBundle.lean`](WallBundle.lean),
[`WallRandomVariables.lean`](WallRandomVariables.lean), [`WallSubgroups.lean`](WallSubgroups.lean),
[`WallCounting.lean`](WallCounting.lean) and [`WallBranching.lean`](WallBranching.lean) state hypotheses
about larger classes of objects than codes, each proved to imply `Wall.CommonDeficit` and hence
`Wall.Conjecture`. For a two-sided code, the entropy of the cells in the rows and columns of a
vertex set is a polymatroid on the 2n vertices of the host that gains at most the new cells of a
vertex and nothing on a vertex's helpers (`IsBundleAdmissible`); one deficit for all such functions
is `BundleCommonDeficit`. Its relatives replace these functions by random variables
(`RandomVariableCommonDeficit`), subgroup indices (`GroupCommonDeficit`), label stabilisers and
class counts (`LabelCommonDeficit` ⟺ `CountingCommonDeficit`, `SeparatedCountingCommonDeficit`), and
labelling systems with recovery and branching q (`BranchingCommonDeficit`, also at the canonical
alphabet alone). Order: bundle ⟹ group ⟹ label ⟺ counting ⟹ separated counting ⟹ branching ⟹
canonical branching ⟹ `Wall.CommonDeficit`, and bundle ⟹ random variables ⟹ `Wall.CommonDeficit`.
Statements by Claude Fable 5.2, Lean by Claude Opus subagents; none of the hypotheses is asserted.
The five files are checked by `check.py` after `WallPermutation`.

**Roadmap:** [`wall.md`](wall.md) states where the wall stands today and lists the direct, indirect
and closed fronts of the attack on it. Read it before choosing work; Claude Fable keeps it current.

**Consolidation:** the [proof-status index](notes/consolidation-status.md) separates
the Lean proofs from the remaining written results and open targets.
Both entropy-to-exact-subcode statements are proved, with a sharper conditional-entropy
bound for a code selected inside one record fibre. The triangle-free grid upper
certificate and its exact row-order comparison are also verified. Paid symmetric/reflexive
normalization now preserves common two-sided rate bounds in Lean, through the native consumers. The
[conditional machine-exclusion table](notes/conditional-machine-exclusions.md)
lists the exact extra fibre, relation and decoder hypotheses needed to apply
the proved code classes through the native transfer. It asserts no new native
extraction or unconditional transposition lower bound.

**Sparse-recovery update:** [half-rank bounds for sparse recovery](notes/subcubic-half-rank.md)
give a shorter proof, a weaker forbidden-pattern condition, and an arbitrary-outgoing-width
bound. The original asymmetric subcubic and directed two-helper results were already in Paper 4's
Lean-verified Theorem S; the note corrects the initial overlap claim. The local last-row lemma is now
[Lean-verified](../lean-machine/LeanMachine/LastRowSupport.lean), even over semirings without
zero divisors. [SubcubicReuse.lean](SubcubicReuse.lean) composes Paper 7's existing N3 and
soft-recovery results: the entire original nonlinear Target B and its coefficient-one error
bound were already proved, also for directed helper subsets. No new certificate search is needed.
The full arbitrary-width theorem is now proved in
[SparseRankBounds.lean](../lean-machine/LeanMachine/SparseRankBounds.lean):
`N ≤ k rank B` over every field, assuming nonzero diagonal, outgoing degree
at most `k ≥ 2`, and the four-arc exclusion, with no incoming-degree bound. A root-reachable
matrix of rank at least two satisfies the sharper `N + k ≤ k rank B + 2`.
[ThreeHelperRank.lean](../lean-machine/LeanMachine/ThreeHelperRank.lean) now proves the
three-outgoing-helper half theorem under the weakened four-arc condition when one-way arcs
enter rows with at most two outgoing helpers. Its rooted form retains the root's exact degree.
[SparseAffineCodes.lean](../lean-machine/LeanMachine/SparseAffineCodes.lean) proves the code
cardinality consequences for arbitrary finite alphabets embedded coordinatewise in any field,
even for nonlinear subsets of the affine solution space. This still assumes affine equations;
it does not cover arbitrary nonlinear recovery under the weakened pattern. Paper 10's Theorem S*
already covers nonlinear recovery under the stronger no-transitive-triangle premise.
The separate nonlinear matching-plus-one-helper theorem is now also
[Lean-verified](../lean-machine/LeanMachine/MatchingRecovery.lean), with an exact ⌊N/2⌋
generating set for partial matchings, all finite alphabets and an attained-record price when
boundary data vary. The Hall selector uses minimal nonempty traps, in which every vertex has
an extra helper inside the set, and can retain one prescribed endpoint of a perfect matching.
No native extraction is implied.

The [pairing/parity-template note](notes/pairing-coset-bound.md) now reuses
[CosetRecords.lean](../lean-machine/LeanMachine/CosetRecords.lean) for its abstract
exact count by attained records on subgroup-invariant sets. Its main geometric
and uniform rate bounds are now Lean-verified. The local
[disjoint-sum extension criterion](../lean-machine/LeanMachine/DisjointSumsExtension.lean)
is also verified for arbitrary target sums and additive-automorphism weights,
without finite alphabet or finite coordinate assumptions.
The [recovery-to-record adapter](../lean-machine/LeanMachine/DisjointSumsRecords.lean)
now proves global separation and exact attained-record counting for ordinary
sums under a chosen-view cover criterion. The
[compatibility adapter](../lean-machine/LeanMachine/DisjointSumsCompatibility.lean)
derives compatibility and the free-coordinate condition from recovery and
kernel invariance. Its local lemmas allow infinitely many blocks; global
separation and exact counting use finitely many blocks, arbitrary additive
alphabets and coordinate types, and also allow empty codes and trivial
alphabets. The [weighted adapter](../lean-machine/LeanMachine/DisjointSumsWeighted.lean)
now extends these results to coordinatewise additive-automorphism weights
by a change of variables, including explicit finite fibre and record counts.
The [involution adapter](../lean-machine/LeanMachine/InvolutionSums.lean)
identifies pair differences with this kernel and proves the exact orbit count.
The [singleton adapter](../lean-machine/LeanMachine/DisjointSumsPinned.lean)
handles active shifts that vanish on prescribed coordinates, recording their
raw values with exact finite accounting. The
[whole-row adapter](../lean-machine/LeanMachine/WholeRow/ParityTemplate.lean)
now proves the record enclosures, incidence count and finite bounded-degree
parity-template bound, including conditional recovery given raw pins,
rectangular arrays and arbitrary lanes. The
[heavy-row adapter](../lean-machine/LeanMachine/WholeRow/ParityTrimming.lean)
constructs the deletion, charges one symbol per discarded block, removes the
reverse-degree premise and proves a uniform vanishing excess over the
active-template baseline. The
[omitted-pair construction](../lean-machine/LeanMachine/InvolutionOmissions.lean)
identifies the exact allowed subgroup, and the
[pairing specialization](../lean-machine/LeanMachine/WholeRow/Pairing.lean)
cancels the fixed-cell term even after trimming. At side length
d≥n(w+2w³n), its rate is at most 1/2+b/N+1/n, with b omitted pairs,
uniformly over finite abelian alphabets and lane counts. All original
fixed-cell shifts are retained initially in that endpoint; the explicit
inactive-fixed-cell variant adds |F∖Inc(ρ)|/(2N) to the rate with the same
threshold. No native correctness-to-invariance extraction is claimed.

The deterministic core of [sparse Shannon-gap amplification](notes/finite-shannon-gap-amplification.md)
is checked in [MacroProjection](MacroProjection.lean), shared
[LiftOrder](../lean-machine/LeanMachine/WholeRow/LiftOrder.lean), and
[FanoLift](FanoLift.lean). Every supplied helper-containment, rectangle-mixing
Fano lift has the explicit gap above one percent between its feasible
polymatroid value and every induced acyclic-set invoice at the stated mixing
threshold. Shared [AcyclicOrder](../lean-machine/LeanMachine/WholeRow/AcyclicOrder.lean)
proves the exact order/acyclic-set identification for rectangular arrays,
strengthened to containment of every acyclic set in a row-order set.
[WholeRowAcyclic](WholeRowAcyclic.lean) specializes it to Fano and the grid.
The complete Fano lift is an explicit instance with growing window 3n;
fixed-degree random existence and growing girth remain written.

The common-deficit transfer now reaches the **robust block Tape Coding
Conjecture** and its existing **adaptive-machine** consumer in
[WholeRowTCC.lean](WholeRowTCC.lean). The actual block graph is embedded in
unit-speed walk dependencies, then cut, priced and grouped into whole-row
fibres. The [proof and declaration map](notes/block-tcc-from-whole-row.md)
record every adapter and the quantitative conventions. The finite invoice
allows arbitrary co-entropy and correctness only on the solving input set.
The standalone target for proving or refuting the sufficient hypothesis is
**[`LeanBacklog.Wall.Conjecture`](Wall.lean)**. It is an open proposition;
the file also proves the original common-deficit hypothesis implies it and
it excludes adaptive linear-time transposers. Importing it assumes no open
theorem. Strict non-equivalence with the original wall is not established.

The adaptive exclusion also follows from the finite criterion in
[WeakWholeRowTCC.lean](WeakWholeRowTCC.lean): only cofinally many dimensions,
canonical alphabets and symmetric reflexive two-sided codes need be tested;
the window and deficit may vary with dimension. Its exact savings need only
exceed one explicit allowance for each resource triple. [Section 8 of the
proof](notes/block-tcc-from-whole-row.md#8-the-weakened-adaptive-only-hypothesis)
states the quantifiers and finite inequality. [Section 9](notes/block-tcc-from-whole-row.md#9-standalone-target-and-the-precise-comparison)
and [FiniteWholeRowPayments](FiniteWholeRowPayments.lean) sharpen its payments
by integer rounding and exact cross overlap; that is the version in `Wall`.
These capacity bounds remain
open hypotheses; no converse or unconditional exclusion is asserted.

The [ingredient ledger](notes/whole-row-ingredient-ledger.md) audits what
the whole-row relaxation forgets: native geometry, common execution,
records, bit cones and uniformity. It separates the existing all-fibre
transfer from the unproved converse to arbitrary network coding. It is a
source audit and written derivation, not a new machine exclusion.

## What is here

| Item | File | Declaration names | Field | Status |
|---|---|---|---|---|
| A. Decoders of bounded weight: odd words have single traces; the half bound | [`A-bounded-weight.md`](A-bounded-weight.md) | `norm_trace_word_le`, `finrank_code_le`, `two_mul_finrank_code_le_of_le_one`, `finrank_code_le_nPlus`, `two_mul_nPlus_le`, `exists_linear_excess` | ℂ | **A1–A4 proved**, with strengthenings |
| B. Codes with a recovery matrix: trace bound, rank bound, sign change | [`B-recovery-matrix.md`](B-recovery-matrix.md) | `two_mul_finrank_fixed_le_of_contraction`, `norm_trace_sq_le_rank_mul`, `two_mul_finrank_fixed_le_of_sign` | ℝ/ℂ and embedded fields for B1–B2; characteristic not two for the sign equation; every field for the bipartite and rank-defect certificates | **proved**, with strengthenings; declarations linked in the item file |
| C. Whole-row decoders: joint frontier rank and the second rule | [`C-second-rule.md`](C-second-rule.md) | `finrank_rowCode_le_rank`, `finrank_rowCode_le_local`, `finrank_rowCode_le` | any field | **C1–C2 proved**, with a local-invertibility refinement |
| D. Comparison bounds over every field; Frobenius form of A4; the fixed-term problem | [`D-comparison.md`](D-comparison.md) | `finrank_code_baseChange`, `finrank_code_add_le`, `two_mul_finrank_code_le_pairing`, `two_mul_finrank_code_le_triangle`, `finrank_code_le_compress`, `exists_linear_excess_frobenius`, `problemR_of_problemS` | any field (D5: ℂ) | **open**: seven obligations in [`StatementsD.lean`](StatementsD.lean); two open problems stated as propositions |
| E. Ranks of block-antidiagonal operators | [`E-mixed-masking.md`](E-mixed-masking.md) | `rank_add_transpose_eq_rank_one_add_mul_self`, `rank_le_rank_antiDiag`, `rank_one_add_mul_self_antiDiag` | any field | **E1–E3 proved**, with sharp stability and partial-matching bounds in [`BlockAntidiagonal.lean`](../lean-machine/LeanMachine/BlockAntidiagonal.lean). Original statements in [`StatementsE.lean`](StatementsE.lean). |
| F. Characteristic two blocks tensor amplification: the parity identity, the threshold witness, the bipartite rank identity, involution seeds | [`F-binary-amplification.md`](F-binary-amplification.md) | `even_anf_sum`, `not_one_on_cosingletons`, `witness_vanishes_on_odd_moves`, `two_mul_rank_one_add_bipartite`, `involution_no_amplification_three` | characteristic two (F3: any field) | **open**: five obligations in [`StatementsF.lean`](StatementsF.lean); written proofs in the item file |

Items A–D date from 12 November 2026 and item E from 1 December 2026. Their written proofs are in the Markdown files.
A1–A4, B1–B3, C1–C2 and E1–E3 are now kernel-checked in Lean. Formalization
does not by itself assess novelty or the adequacy of hypotheses for a particular machine model.

## How the files fit together

- Each Markdown file has the statements in ordinary notation, proof outlines, a map to the verified
  declarations, and what the result is for.
- [`Statements.lean`](Statements.lean) now imports the completed libraries without redeclaring their
  results. It contains no proof placeholders. Check it against Lean and Mathlib v4.34.1:
  ```
  cd lean-machine && lake env lean ../lean-backlog/Statements.lean
  ```
  It belongs to no Lake package and is not built with the papers.
- [`StatementsD.lean`](StatementsD.lean) holds the open obligations of item D, each with `sorry`. It
  needs `lake build LeanMachine.BoundedWeight.Asymptotic` first and is checked the same way.
- [`StatementsOrderWindow.lean`](StatementsOrderWindow.lean) is now a compatibility import of the proved
  window bound `(w+1)·minimumCost ≤ w·|J|·(|R|+1)` in `LeanMachine.WholeRow.OrderAverage`.
  Paper 21's [formalization queue](notes/paper21-formalization-queue.md) records the remaining items.
- [`StatementsWindowTwo.lean`](StatementsWindowTwo.lean) is a compatibility import of the proved
  rectangular window-two order bound in `LeanMachine.WholeRow.WindowTwo`. Paper 21 gives its
  cardinality and alphabet-uniform half-rate consequences.
- [`StatementsWholeRow.lean`](StatementsWholeRow.lean) defines the open linear D1 and covariant-group
  D8 conjectures as `Prop`s, with separate fixed-field and uniform-in-field variants. It asserts neither
  conjecture. Its helper lemmas check covariance, group-algebra conventions, ambient dimension, and
  rank-nullity, using only standard Lean axioms. Check it from `lean-machine/` with
  `lake env lean ../lean-backlog/StatementsWholeRow.lean`.
- [`StatementsRowSpread.lean`](StatementsRowSpread.lean) defines the geometric bridge
  and open **nonlinear** whole-row rate targets, including the canonical growing alphabet.
  It proves the exceptional-column, raw-boundary, and rectangle adapters.
- [`WindowSpread.lean`](WindowSpread.lean) now proves the complete quantitative and
  qualitative geometric row-spread targets. Its stronger theorem allows an output prefix
  of at least `d*d*b` appends and proves new-cut cost at most `63εL/64`, at most `21εd/32`
  exceptional rows, unchanged depth, and every new cut before the horizon. The original
  theorem follows directly. All endpoints use only standard Lean axioms.
- [`ConeCodeTransfer.lean`](ConeCodeTransfer.lean) counts arbitrary encoder/raw-bit fibres,
  reusing the entry-address and exceptional-column lemmas. Its finite bound needs no
  positivity assumption on the dimensions or exponent.
- [`RowSpreadCrux.lean`](RowSpreadCrux.lean) completes the conditional coding transfer:
  a common positive whole-row deficit along the canonical alphabets implies Paper 14's
  literal native `Crux` and excludes oblivious linear-time transposers. The general proof
  is uniform over any prescribed family of positive bit widths. A separate theorem needs
  only one explicit window and retains the sharper `169ε/64` threshold. The native
  finite theorem allows arbitrary traces and initial cuts, with `d≥4`, `b≥1`, and the
  stated time/depth bounds. No capacity conjecture or unconditional exclusion is proved.
- [`LocalRecordViews.lean`](LocalRecordViews.lean) turns fixed local views of a
  common record into induced index codes after exterior conditioning, reusing
  Paper 5's fibre bound. Its finite count allows arbitrary finite source and
  record alphabets. Binary wrappers allow unequal record widths, fractional
  patch covers and summable local errors; the uniform invoice is
  `s*C*m ≥ L/2 − Σe`. No native cover, causal extraction or local capacity
  premise is proved. [Statement and scope](notes/local-record-view-covers.md).
- [`SameTable.lean`](SameTable.lean) is replay-checker tooling for the exact top of the
  [ingredient ledger](notes/whole-row-ingredient-ledger.md#5-converse-formalization-source-audit-and-effort-estimate):
  finite local table checks imply exact execution, and a common-motion family
  with one fixed table and time constant is equivalent to the first paper's
  `ObliviousLinearTimeTransposable`. The per-size iff is exactly B1's
  `ObliviousLinTime`, with no overhead. The one-input replay lemma assumes
  neither obliviousness nor transposition. This is a routine semantic restatement,
  not a new capacity result. No adaptive-family equivalence,
  arbitrary-network-code compiler or machine construction is claimed.
- [`TwoSidedCodeTransfer.lean`](TwoSidedCodeTransfer.lean) defines arbitrary nonlinear
  two-sided codes and proves their finite upper bounds transfer to one-sided codes at
  half the deficit, for every nonempty finite alphabet. It verifies the canonical
  common-deficit equivalence and reuses the native crux/exclusion endpoints, including
  the direct `169ε/32` threshold. The capacity hypothesis remains open. The
  [two-sided note](notes/two-sided-whole-row-codes.md) distinguishes these formal results
  from its written finite examples and the alternative direct pair-message invoice.
- [SymmetricHelpers.lean](../lean-machine/LeanMachine/SymmetricHelpers.lean) and
  [NormalizedCodeTransfer.lean](NormalizedCodeTransfer.lean) formalize paid normalization
  to symmetric, reflexive helper relations, retaining the exact fixed-cell overlap and,
  more sharply, the number of attained records. [NormalizedRateTransfer.lean](NormalizedRateTransfer.lean)
  proves equality of common normalized and unrestricted two-sided rate bounds, preserving
  all-alphabet and canonical-width quantifiers. Its native consumers retain half the
  normalized deficit; the direct one-window condition adds only 2w/(R+1) at window w+R+1.
  No capacity bound, source symmetry or decoder linearity is introduced.
- The proof chain reuses actual native definitions:
  [interval amortization](WindowAmortization.lean),
  [native visits and labels](WindowLabels.lean),
  [finite-list/count adapter](WindowCounting.lean),
  [exact guards](WindowGuards.lean),
  [coarse dependency paths](WindowConeWindows.lean),
  [work-window counting](WindowWorkCounting.lean),
  [input/output rows](WindowRows.lean),
  [cone row covers](WindowRowCover.lean), and
  [quantitative budgets](WindowBudgets.lean).
  [WindowPages.lean](WindowPages.lean) independently proves the noncrossing page quotient;
  it does not assert endpoint uniqueness after contraction.

Check the entire row-spread chain using the existing pinned dependencies:

```sh
cd High-Rate-Separated-Storage-Codes-and-Tape-Transposition/lean
lake env python3 ../../lean-backlog/check.py
```

The helper script puts `.olean` files only in the package's ignored `.lake` directory.
After this build, optional module names check selected modules against the built dependencies,
for example `lake env python3 ../../lean-backlog/check.py WindowSpread`.

- The original statements remain in Git history. Compatibility checks verified them against the
  shared declarations with no weakened hypotheses. The item files describe the generalizations
  and refinements; their Lean declarations are authoritative.

## What "done" means

- A proof with no `sorry`, `admit`, `native_decide` or new axioms, depending at most on `propext`,
  `Classical.choice` and `Quot.sound`.
- The finished code goes to [`lean-machine/`](../lean-machine/) under its rules (one file
  `LeanMachine/<Name>.lean` or a folder with a README; add the module to `LeanMachine.lean` and the
  theorems to `Axioms.lean`), or to a paper's library if a paper is written around it.
- Update the status column above, and remove the item's statements from `Statements.lean` once they
  are proved elsewhere.

## Completion status

Written research notes supporting item D, not yet Lean-verified:

- [Finite-field lifting, joint-image surgery and expansion cores](notes/finite-field-expansion.md).
- [Linear comparison kernels for fixed-seed identity lifts](notes/identity-lift-comparison.md),
  including a characteristic-two refinement and exact finite comparison certificates.
- [Loop-adjusted controls for sheared helper relations](notes/shear-loop-controls.md),
  with 29 exact finite capacities, one remaining interval, and the corrected baseline.
- [Three-term seed assemblies](notes/three-term-seed-assemblies.md): a +3 bound
  for compatible assemblies, the limits of the minimal-counterexample reduction,
  and a unitary-classification obstruction to involutive seeds.
- [Involutive decoders: paired cuts and product spaces](notes/involutive-product-spaces.md):
  a reduction to strictly expanding cores and a characteristic-free quadratic-growth
  exclusion, covering the common unital factor-space case.
- [An explicit small-coefficient shear bound](notes/shear-small-coefficient-bound.md):
  zero asymptotic rate below a proved threshold for the three-helper N family over complex numbers.

Written notes for the covariant whole-row front D8:

- [Closed words, one-sided certificates, and distant helper loops](notes/covariant-word-baselines.md):
  a `(2/3 − o(1))` floor on a particular upper-bound expression, the ordered-support boundary correction,
  an exact scalar-monomial baseline, and distant sector gains with zero regular-representation gain.
  Run `python3 lean-backlog/tools/covariant_word_controls.py` from the repository root for the exact
  finite checks; the mathematical results in this note are not yet Lean-verified.

Native extraction and source audit:

- [Whole-row shape after an additional cheap cut](notes/row-spread-of-cones.md):
  a fully Lean-verified extraction for every native trace, with explicit constants for
  $d\ge4$ and every $b\ge1$. Any common positive whole-row deficit, uniform along the
  canonical growing alphabets, would imply the full native crux at each fixed depth.
  The implication and its conditional machine-exclusion corollary are now Lean-verified.
  No capacity bound or unconditional machine exclusion is asserted.
  Section 16 gives reviewed written support tests: a forward window and bounded actual
  mutual degree force almost every radius-`Ω(√log d)` ball to be bipartite, uniformly in
  lane count. This does not exclude Paper 15's separated tower.
- [Sparse encoders and nonlinear cores](notes/sparse-encoder-cores.md): reviewed
  written proofs for whole-row codes with injective full-cube encoders over any
  common finite alphabet, at fixed forward window.
  Exact source peeling gives asymptotic rate at most 2/3 at support two, and
  at most (1+μ)/4 at mean support μ<3 with bounded maximum support. The note
  computes the majority tensor generator's supports and shows that every
  independent-source encoder onto its displayed subspace has growing mean
  support. It makes no such claim for the full kernel or binary syndrome fibres.
  These results are not Lean-formalized and do not supply a native encoder.
- [Simplex-code calibration](notes/simplex-code-calibration.md): a reviewed written
  construction of rate $2/3-o(1)$ at window $(1+o(1))d^{1/3}\log d$, improving
  the projective-plane window exponent. Exact finite controls include the Fano
  three-bit code with 119 information bits, and computer-assisted scalar Fano
  dimension 39 over both $\mathbb F_2$ and $\mathbb F_3$. These results are not
  Lean-formalized and do not settle the fixed-window question. The linked
  reproduction folder supplies independent certificate checks.
- [Fano Shannon certificate](notes/fano-shannon-certificate.md): the full
  Shannon value is exactly 119/3, strictly below the exact acyclic/order
  bound 41. An independently replayed 33-term rational certificate proves
  the upper bound for arbitrary sources and nonlinear recovery; the known
  three-lane construction attains it over every finite base alphabet.
  This is a finite improvement beyond order, not an asymptotic native
  exclusion. The paid residual inequality, full 49-cell adapter, exact
  Shannon attainment by polymatroids and order calculation are now
  Lean-verified; the [status index](notes/consolidation-status.md) names
  the declarations. The rectangular order/acyclic-set identification and
  full-host gap against every acyclic invoice are also Lean. The
  three-lane code realization is Lean-verified in paper 21's package
  ([FanoLaneCode](../Tape-Transposition-and-the-Matrix-Coding-Conjecture/lean/MatrixCoding/FanoLaneCode.lean)).
- [Finite-gap amplification](notes/finite-shannon-gap-amplification.md):
  any strict finite Shannon/order gap persists at positive density on
  growing fixed-window hosts, also with incidence girth Ω(log d) at the
  same degree bounds. Fano gives both degrees at most 3600 and a gap
  exceeding one percent of all cells. This separates proof methods;
  these hosts already have an order-based deficit. The
  [paid Fano inequality](notes/fano-soft-recovery.md) charges arbitrary
  recovery errors, and the [orbit dictionary](tools/fano-shannon/orbit-dictionary.md)
  makes its certificate geometric. The per-coordinate paid Fano inequality
  is Lean-verified; deterministic amplification and the acyclic comparison
  are also Lean, while sparse existence, girth and the joint-column-error coefficient
  retain independently reviewed written proofs.
  The [PG(2,3) calibration](notes/projective-plane-order-calibration.md)
  gives order 140 and triangle lower bound 130, without a new Shannon upper.
- [Two-sided whole-row codes](notes/two-sided-whole-row-codes.md): a
  translated-intersection argument makes common-deficit existence
  equivalent to the one-sided question, with at most a factor-two loss.
  Fixing heavy rows and columns also makes symmetric helper relations
  sufficient, at arbitrarily small additional asymptotic cost.
  It supplies the native crux at half the two-sided deficit through the
  existing transfer. The cyclic host has exact all-alphabet two-sided
  capacity and Shannon exponent d(d+1)/2+1 for every d≥2; basis-eight
  stays at 46. Two finite row/rectangle bounds are sharpened as well.
  The finite upper-bound transfer, canonical equivalence and native
  endpoints are [Lean-verified](TwoSidedCodeTransfer.lean). Symmetry
  normalization and exact examples remain reviewed written proofs.
  Reproduce the finite certificates with
  `python3 lean-backlog/tools/two_sided_controls.py`.
- [Triangle-free grid gap](notes/triangle-free-shannon-gap.md): an exact
  18-term certificate gives 21≤Sh_res≤114/5<23 on the rectangular grid;
  the exact Shannon value and capacity remain open. Complete cloning
  supplies an 18×18 square base with no residual mutual triangles and
  the same normalized gap. The paid information constant is at most
  30/11, below the soft order value 36/13. The grid upper bounds, scalar paid
  inequality, triangle-freeness and row-order values are Lean-verified
  ([status](notes/consolidation-status.md)). The
  [robust coarse-pattern bound](notes/paid-coarse-patterns.md) gives
  Sh≤d²−4dG/21 from G columns fitting a balanced Fano layout, and proves
  why optimizing that count cannot give a deficit uniform in the window
  on random high-order hosts. This coarse-pattern result, the grid lower code
  and the square adapter remain reviewed written proofs, with exact checks
  where finite. No new native exclusion follows.
- [Quadrangle grid code](notes/quadrangle-grid-control.md): ten copies of
  the existing grid code cover every residual cell of GQ(2,2) twice.
  The two-lane construction gives 105 residual information symbols in
  180 entries, and 150 in the full 225-entry array, for every square
  alphabet cardinality. In particular its residual soft constant is at
  least 12/5, refuting the proposed value 2. Written and exactly checked,
  not Lean; no claim about the asymptotic fixed-window question.
  The [classical-family extension](notes/triangle-free-hosts.md#7-grid-lanes-on-every-classical-parabolic-quadrangle)
  uses s grids per residual cell of Q(4,s), for every prime power s≥2,
  and gives residual rate 1/2+1/[4(s+1)] with s lanes. Its soft-constant
  lower bound is 2+2/(2s+1). This is a reviewed written proof; window and
  alphabet width grow along this family.
- [Far cells and the Clebsch control](notes/far-cell-calibration.md): a
  Lean-verified whole-row embedding of the existing Clebsch code puts ten
  bits on sixteen far cells with all near cells fixed. This refutes the
  conditioned far-half principle; by itself it does not refute the global
  near-cell allowance. The note also states the required reverse-degree and
  component-radius qualifications.
- [Diagonal codes and window-dependent excess](notes/diagonal-code-calibration.md):
  the reviewed hypercube construction rules out every fixed-radius allowance
  with a window-independent constant. All odd folded cubes force an exponential
  window coefficient. A general-group theorem also bounds mutual-only
  within-diagonal decoding by half rate plus a vanishing term, with
  correlations allowed and shared advice charged. The basis host at $d=16$ has exact all-alphabet capacity
  $q^{176}$; the Clebsch binary case remains 210–211. A bounded two-sector
  covariant enumeration supplies no gain. The placement lemma is strengthened
  and Lean-verified for arbitrary functions; general rank and capacity arguments
  have written proofs and exact controls, without a new native exclusion.
- [Two-token mutual graphs and an oriented-code control](notes/two-token-and-oriented-controls.md):
  the reviewed odd-closed-walk identity does not bound distinct sectors. The
  known Paley tournament's 16-word binary code and universal nonlinear upper
  bound `q^4` are Lean-verified in [PaleyTournament.lean](PaleyTournament.lean).
  Written group-component and spectral deletion bounds explain why the
  diagonal theorem does not extend by cheaply making the full mutual graph
  bipartite. A fixed-coordinate reveal corollary retains the code's entropy
  deficit; no general capacity bound follows. Exact controls run with
  `python3 lean-backlog/tools/two_token_controls.py`.
- [Bounded sector coupling](notes/bounded-sector-coupling.md): a reviewed
  written theorem extends the group half-rate bound to arbitrary recovery
  components meeting boundedly many sectors, with a quantitative error and
  a positive-density requirement on larger components. An elementary
  short-walk argument reuses the earlier diagonal theorem. A separate
  near-abelian theorem covers every whole-row decoder on that class of
  group relations. Sharper square-root bounds, exact directed good-sector
  capacities and finite construction certificates accompany the proof.
  [SectorWalks.lean](SectorWalks.lean) checks seven algebraic identities,
  not the capacity theorem; run `lake env lean ../lean-backlog/SectorWalks.lean`
  from `lean-machine/`. The finite controls need only Python's standard
  library and have commands in the note.
- [Symmetry and locality barriers](notes/symmetry-and-locality.md): reviewed
  written all-field symmetry bounds (with a sharper cubic expression in
  good characteristic), an exact universal zero-corner
  characterization, and a local-rule normal form up to rank $O(d)$.
  A common factor algebra of dimension $o(d^2)$ suffices for half rate;
  fixed-radius local rules on growing finite groups are excluded over
  every field. The amenable-source result includes nonlinear codes and all alphabets.
  Exact SL₂ exceptional sets and ordinary-character thresholds accompany
  the proofs, together with field qualifications and the sparse-Bruhat
  exclusion. The balanced SL₂ indicator family has exact common factor algebra
  of dimension `d²/2` and a `3/4` cap over every field; that restricted search is
  parked without a construction. No new Lean or native exclusion is claimed. Reproduce with
  the commands in the note.
- [Row-spread controls](notes/row-spread-controls.md): exact finite checks and a written
  block-reversal counterexample to the stronger inference of a bounded global monotone
  row-word cover. Run `python3 lean-backlog/tools/row_spread_controls.py` from the repository
  root. No finite test replaces the unbounded written proofs.
- [Window pages and input attachments](notes/window-pages-and-input-attachments.md):
  the one-work-tape separator calibration, a sufficient row-separator bound, and a
  geometric control showing why work-window planarity alone is insufficient. The
  control does not claim a fixed one-work-tape compiler. Exact page controls run with
  `python3 lean-backlog/tools/window_page_controls.py`.
- [Grid labellings and amplified storage codes](notes/grid-labellings-and-amplified-codes.md):
  a written quantitative half-rate bound for fixed-window grid codes with coordinate
  components of size `o(log d)`, extended to every recovery rule of a product code with
  blocks of that size. It excludes slowly padded high-rate fibres from Paper 15 under
  every balanced grid labelling. A separate argument excludes the standard contiguous
  layouts of its original displayed decoder at canonical entry width. In the growing
  majority tower, its displayed support cannot have column labels that omit any tensor
  factor at canonical width. A shortened-code bound separately rules out tensor-cylinder
  columns for every decoder of the full field kernel, with arbitrary row labels.
  Fully mixed partitions and alternative binary-fibre decoders remain open.
  The first helper-column intersection test alone is now exhausted: every bounded-degree
  loopless support passes it for some balanced columns at canonical width. A separate
  derangement-model counting bound shows that such supports usually still have no
  fixed-window presentation. Neither statement bounds high-rate codes; together they
  isolate the need for one compatible transversal row partition.
  The row-spread note's §8 records the paid
  reverse-degree normalization and exact coset-index criterion; their incidence controls
  run with `python3 lean-backlog/tools/grid_labelling_controls.py`. These grid results
  are not yet Lean-verified and give no new native-machine exclusion.

- [Native cone properties and the remaining extraction problem](notes/native-cone-property-audit.md):
  the D4 comparison table against Papers 13 and 15, exact theorem scopes, remaining schedule classes,
  and a written selected-fibre success test using Paper 15's existing patch bounds. No new
  transposer class is excluded. The later row-spread note supplies a conditional tie
  missing when this comparison was written; obtaining the needed coding deficit remains open.
- [Transported closure and native bit cones](notes/transported-closure-native-audit.md):
  assigning recovered coordinates to their firing rules proves N−seed≤Σα_j.
  Thus transported closure with additive message costs cannot improve the optimal
  one-copy acyclic bound, even on actual bit cones. The bounded native audit also
  distinguishes time occurrences from raw bits and corrects the isometry premise.
  Its finite assigned-rule and invoice bounds are now proved in
  [ClosureBarriers.lean](ClosureBarriers.lean). The sharper empty-rectangle
  barrier and invoice are [Lean-verified](RectangleBarrier.lean) as well,
  allowing different helper relations in the copies. The native audit and multi-option
  extension remain written; no new native capacity theorem is asserted.

Item D is open (see its file). A, B and C are complete, including the originally optional C1 rank bound. No original proof
obligations remain. The shared library also supplies reusable spectral, approximation,
coordinate-capacity and sequential-dimension lemmas.

The field-scope review adds verified scalar-extension transfers and arbitrary-field
rank-defect and bipartite certificates. It does not prove a finite-field counterpart of A4.
B's item file also records a written, not yet Lean-verified, extension of B2 to arbitrary
ordered fields; this is an additional result, not an unfinished original backlog item.
