# What the verification covers

[Rebuild instructions](REPRODUCING.md) · [Proof and paper index](v2/ARTICLES.md) · [Literal Lean output](v2/reference/print-axioms.txt) · [Internal reviews](v2/REVIEWS.md) · [Dependency counts](v2/COMPUTATION.md)

## A theorem starting with the graph

Open [`Bound23/Final.lean`](v2/formal/src/Bound23/Final.lean). The theorem `L128.Bound23.original` quantifies over a finite vertex type, a Mathlib `SimpleGraph` and a real function $w$. Its hypotheses exclude a triangle, require $w_v\ge0$ at every vertex, and require $\sum w_v=1$. The witness $f$ lies between zero and $w$, sums to $1/2$, and satisfies

$$
\frac12\sum_{i,j:\,i\sim j} f_i f_j < \frac{23}{1000}.
$$

This is an existence theorem, independent of the definition of an infimum. [`minimum` and `strict_iff`](v2/formal/src/Bound23/Minimum.lean) justify the formulation `beta_lt` for the attained minimum. The proof uses the given weights throughout. There is no assumption of positive minimum weight, rationality, a maximizing weight, or regularity. Rounding gives `finite_strict` for $n>0$ and `finite_weak` for all finite orders. The right-hand side of the strict statement for $n=0$ would be zero.

### Reachability of the numerical proof

* An alleged counterexample has $\rho=2E(w)\in[23/125,1/2]$. The first inequality tests $w/2$. The upper bound follows from disjoint neighbourhoods. [Six closed intervals](v2/formal/src/Bound23/Six.lean) cover this domain.
* A list of terms describes each interval. The [upper computation](v2/formal/src/Bound23/SumAll.lean) rounds **each signed contribution upwards** to a multiple of $10^{-30}$ and proves the final coordinate estimates. The corresponding integer checks are available through the [independent decoder](v2/tools/crosswalk.py).
* On the same lists, [`support_charge`](v2/formal/src/Accord/Main.lean) proves the aggregate inequality for 1,078 guards, 304 signed links and three nonzero objectives. [`gram_prices`](v2/formal/src/Even/Result.lean) evaluates 672 Gram contributions as conditional squares. Labels are sampled independently with replacement. Repeated images have positive probability and remain in the identities.
* [`Price.once`](v2/formal/src/Bound23/Census.lean) checks the partition of the remaining 10,951 occurrences. [`paid`](v2/formal/src/Bound23/Final.lean) derives their physical inequalities. [`one_program`](v2/formal/src/Bound23/Programs.lean) joins the upper and lower estimates. The final proof supplies the requisite partition and projection results before closing the cover. No row, price identity or certificate sign is assumed in the graph theorem.

| Interval, including both endpoints | Terms | Summed coordinates | Minimum integer margin at scale $10^{30}$ |
|---|---:|---:|---:|
| $[23/125,2617/10000]$ | 3,689 | 1,230 | 5068812992203249755495335 |
| $[2617/10000,59/200]$ | 3,531 | 1,230 | 49369467845148332737073 |
| $[59/200,157107/500000]$ | 340 | 820 | 271726434755294356785217490 |
| $[157107/500000,15763/50000]$ | 2,069 | 820 | 920742420988389918447604 |
| $[15763/50000,3197/10000]$ | 1,745 | 820 | 2261292016828215609641290 |
| $[3197/10000,1/2]$ | 1,634 | 820 | 8318074213990244907076596973 |

These are residuals of the separating calculations. They do not measure an improvement to the stated bound. The [machine-readable table](v2/crosswalk.json) distinguishes each interval of application from the support interval of its certificate. A rule can retain its original slope when restricted. A test in the [internal review](v2/review/public/REVIEW.md) exhibits the error caused by substituting the wrong endpoint.

| Physical proof in Lean | Occurrences |
|---|---:|
| [Direct neighbourhood rules](v2/formal/src/Price/Direct.lean) | 6,404 |
| [Paired operator estimates](v2/formal/src/Operator/Main.lean) | 2,920 |
| [Alternative branches](v2/formal/src/Ramp/Main.lean) | 484 |
| [Three edges](v2/formal/src/Marginal/Main.lean) | 9 |
| [Left endpoint](v2/formal/src/Marginal/Leaves.lean) | 7 |
| [Cubic terms](v2/formal/src/Cubic/Main.lean) | 400 |
| [Variable quotas](v2/formal/src/Chambers/Result.lean) | 160 |
| [Restriction](v2/formal/src/Chambers/Native.lean) | 23 |
| [Elimination by sign](v2/formal/src/Fork/Main.lean) | 415 |
| [Projection from larger samples](v2/formal/src/Projection/Main.lean) | 129 |

Root and outcome laws are extended to nine and ten positions only where required. Independent readers check 410, 1,897 and 12,172 isomorphism types at orders eight, nine and ten. Counts in the two tables include multiplicities.

### Two published partition results

[`Selection.Partitions`](v2/formal/src/Selection/Input.lean) expresses the equal-size cases of [Balogh, Clemen and Lidický](https://doi.org/10.1016/j.ejc.2023.103841), Theorems 1.1 and 1.6. For $j=2,3$ and all sufficiently large $n$ divisible by $j$, the partition into $j$ equal parts has total internal cost at most $n^2/(4j^2)$ for a suitable choice of the parts. Their results and numerical work are credited in the [fixed-mass paper](v2/documents/fixed_mass/en/fixed_mass_en.pdf).

The intermediate implication `L128.Selection.selection` takes this statement as a parameter. [`L128.Balance.two`](v2/formal/src/Balance/Two.lean) and [`three` and `partitions`](v2/formal/src/Balance/Main.lean) supply the proofs. The three-part calculation uses 107 seven-position types, 18 matrices expressed by integer factors, and five restrictions justified on the graph. The original optimisation software and floating point candidate matrices are not part of the proof. [`L128.Balance.selection`](v2/formal/src/Balance/Selection.lean) is the corresponding theorem with the intermediate hypothesis discharged.

## Boundaries for the other papers

| Paper | Formal result | Additional written arguments |
|---|---|---|
| Prescribed marginals | The sharp expected-cost theorem for a nonnegative weighting on a finite triangle-free graph, its linear-cost and cut consequences, and the one-edge obstruction | The text explains the choices of laws and the provenance of the partition estimates. |
| One third | [296 named proofs](v2/third/verification/SCOPE.md) and [153 more](v2/hex_extension/verification/SCOPE.md). The supplement proves the finite reduction, the Andrásfai estimate and the ordered array inequality. For weighted minimum degree strictly above $1/3$, `Finite.strict_degree` uses the explicitly typed structural theorem of Łuczak, Polcyn and Reiher. | At the non-strict endpoint the ordered sample still has to be obtained from the colouring in the written argument. The full graphon, equality and deficit results use written structural and limit steps, including approximation, compactness and local pentagon stability. |
| Bipartisation | [Finite weighted profile](v2/formal/src/PetersenCurve/Optimal.lean), finite extension, [identification at the endpoint](v2/formal/src/PetersenCurve/Identification.lean) and [linear stability and equality](v2/formal/src/PetersenStability/Main.lean) for deletion cost at most $3/100+2\cdot 10^{-14}$, including zero weights | The extensions to graphons and fractional edge intensities are proved in the article. |
| Maximum cuts | [Finite weighted cut and height implications](v2/formal/src/PaperRoots.lean) | [Per-statement map](v2/heritage/PAPER_LEAN_MAP.md), including the exact hypotheses for intermediate inequalities. |
| Three colours | [Finite proof](v2/formal/src/Colours/Main.lean) from the graph with prescribed colouring, nonnegative weights and admissible edge intensities. Includes the 307 coloured types and the ordinary graph corollary. | The literature comparison and alternative transfers have their own scope. |
| Paths | [`finite_path` and `finite_band`](v2/formal/src/Paths/Main.lean), including the induced path identities, penalties, sharp quadrilateral estimates and equality classes on finite spaces. Only standard foundations. | The graphon proof, including null sets and measurable quotients, is given in the text. |
| Low density | [Subweight profiles and all 334 inequalities](v2/formal/src/Tariff/Main.lean) lead to the [strict density implication](v2/formal/src/Density/Main.lean) for finite real weights and edge intensities. If $1/50\le b\le\beta$, then $\rho>(7751/800)b$. The 5,693 subdivisions use kernel reduction. The full theorem also uses compiled checks. | The example separating adaptive and scalar rules is justified by the [independent finite computation](v2/review/density/REVIEW.md). |
| Cyclic square | [Expansion and nonnegativity](v2/formal/src/Helpers/Eight.lean) for arbitrary functions with the two pointwise identities and independent finite draws, including coincidences. Only standard foundations. | Two [integer reconstructions](v2/review/eight/REVIEW.md) check the concrete distribution, rank and separating sign. The infinite extension and local geometry arguments are written proofs. |

## Foundations, compiled computations and audit

The Lean toolchain is 4.21.0 with Mathlib at `308445d7985027f538e281e18df29ca16ede2ba3`. The standard foundations reported here are `propext`, `Classical.choice` and `Quot.sound`, or subsets of these. In the universal graph theorem an additional axiom occurs.

~~~text
'L128.Bound23.original' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~

`Lean.ofReduceBool` is the bridge used by `native_decide`. It places trust in the compiled evaluation of finite checks, including permutation, extension, matrix and coefficient calculations. The result is a Lean proof with a compiler dependency. It is not a kernel-only reduction. Inspecting the **types** of axioms as well as the proof bodies finds `Lean.trustCompiler` below `Lean.ofReduceBool` via `Lean.reduceBool`. The audit checks that it has no independent route into the proof. A typed mathematical premise is visible in the theorem statement even when it does not introduce an axiom.

[Principal theorems](v2/reference/principal.json) list the reachable compiled checks individually. [Local proofs](v2/reference/local-proofs.tsv) include directly evaluated and transitive uses. [The module summary](v2/reference/summary.json) distinguishes unique theorem constants from occurrences in modules. The recorded graph is obtained by reading all reachable theorem bodies and types in the compiled objects. The comparison checks the literal `#print axioms` results against those paths. Unreachable compiler-generated declarations are [listed separately](v2/reference/unreachable-compiler-stubs.tsv). There are no permitted proof holes or new project axioms.

The [degree-paper audit](v2/third-reference/summary.json) uses its own closure. Ten older modules in that closure contribute ten direct compiled checks, but no such check is reached by the 449 named proofs added for this paper. The proof sets overlap in older sources. Adding their module counts would double count some work.

The [older articles](v2/heritage/PRIOR_ARTICLES.md) have separate evidence, including explicit max-cut premises for the earlier forest and formal calculations of signs for the later $477/20000$ release. No change in the scope of an older Lean theorem is implied by a proof in this edition.
