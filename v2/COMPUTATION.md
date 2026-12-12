# Reading the formal evidence

[Theorem statements](../VERIFICATION.md) · [Instructions](../REPRODUCING.md) · [Review reports](REVIEWS.md) · [Article index](ARTICLES.md) · [Auxiliary inequalities in both languages](LEMMAS.md)

## Which claim is being checked?

The weighted theorem is `L128.Bound23.original`. Its conclusion exhibits an actual half. The [source](formal/src/Bound23/Final.lean) also gives the strict inequality for the minimum and the integer rounding argument. The [six numerical ledgers](crosswalk.json) reconcile 13,008 summands independently of the Lean proof. The combined lower and upper estimates have opposite signs for the very same sum. In particular the proof of the graph theorem does not take a set of feasible rows as input.

The following counts refer to the dependency graph reachable from **one declaration at a time**. The first column abbreviates the prefix `L128.`. A module is counted when a reachable constant belongs to it. An imported file may have no such constant. The last column counts distinct declarations that call the compiled-evaluation axiom directly. Several main results can use the same calculation.

| Declaration | Project modules reached | Local proof terms | All constants reached | Compiled checks reached |
|---|---:|---:|---:|---:|
| `Bound23.original` | 2,830 | 11,411 | 33,282 | 1,751 |
| `Bound23.beta_lt` | 2,831 | 11,416 | 33,292 | 1,751 |
| `Bound23.finite_strict` | 2,834 | 11,439 | 34,492 | 1,751 |
| `Balance.two` | 15 | 69 | 7,105 | 0 |
| `Balance.three` | 165 | 467 | 9,138 | 3 |
| `Balance.selection` | 206 | 919 | 13,464 | 3 |
| `Density.intensities` | 370 | 1,622 | 14,922 | 52 |
| `Density.ordinary` | 373 | 1,646 | 16,143 | 52 |
| `Colours.ordinary` | 128 | 672 | 11,836 | 54 |
| `PetersenStability.finite_window` | 114 | 950 | 12,543 | 0 |
| `PetersenStability.finite_equality` | 127 | 1,091 | 13,538 | 0 |
| `Paths.Plan.finite_path` | 33 | 388 | 10,401 | 0 |
| `sparse_halves` | 19 | 145 | 10,658 | 0 |
| `Helpers.eight` | 4 | 28 | 6,212 | 0 |

[Full reachability lists](reference/principal.json) · [Literal axiom reports](reference/print-axioms.txt) · [Module and data checks](reference/closure.json)

For the original weighted theorem, 1,269 of the 1,751 calls have names under `L128.Bound23.Price`, 227 under `Operator`, 94 under `Cubic`, 92 under `Even` and 66 under `Ramp` in the same namespace. The last three occur in `L128.Balance.Gram`. These numbers concern proof terms. They have a different meaning from the multiplicities of prices, inequalities and squares.

## The two builds

| Scope | Main and seven companions | One-third paper |
|---|---:|---:|
| Project modules compiled | 3,306 | 636 |
| Theorem entries across modules | 17,551 | 4,458 |
| Repeated entries with identical types and bodies | 91 | 7 |
| Distinct local theorem constants | 17,460 | 4,451 |
| Reachable constants including library dependencies | 56,978 | 43,892 |
| Named declarations with a matched axiom report | 4,459 | 2,117 |
| Principal declarations inspected individually | 78 | 449 |
| Direct compiled checks | 1,853 | 10 |
| Distinct local theorems depending on compiled evaluation | 4,724 | 27 |

Sources shared by the two builds account for 18 identical files. There are **3,924 distinct Lean module sources** in their union, excluding library packages and the separate inspection utility. A Lean declaration count includes local lemmas and compiler-generated proofs. It is not a count of independent mathematical contributions.

The [degree-paper graph](third-reference/principal.json) has no compiled dependency among its 449 named results. All ten compiled checks there belong to older modules. The type of `SparseHalfSuite.Graphon.Third.Finite.strict_degree` has a classification premise. In particular its short list of axioms cannot be used to infer that a proof of the classification is included. Read the [statement and scope](hex_extension/verification/SCOPE.md) with the [bilingual paper](ARTICLES.md).

## How to inspect the result

The [main summary](reference/summary.json) and the [degree summary](third-reference/summary.json) list the modules responsible for each direct use of compiled evaluation. The [Lean inspection program](formal/tools/Depend.lean) starts at every theorem of each project, follows constants used in types and bodies and records their origins. Shared theorem names must have identical types and proof terms. The [Python graph audit](tools/ledger.py) starts independently from the recorded edges. It checks the origin lists and all reachable axioms, including whether any local proof could reach `Lean.trustCompiler` by a path bypassing `Lean.ofReduceBool`. Reproducing the graphs from the compiled proof objects requires the last step of the [Lean rebuild](../REPRODUCING.md).

The build uses Lean 4.21.0 with one thread per module. The compilation receipts record the source and object digests, pinned dependency information, invocation time and compiler output. A recorded pair of matching digests checks identity of files. A clean run of the compiler checks the proof. A review of the mathematical statement is needed to tell whether this proof addresses the intended problem.
