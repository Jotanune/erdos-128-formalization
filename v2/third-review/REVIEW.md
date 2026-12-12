# Audit of the strict bound 23/1000

[Versión en español](REVISION.es.md)

**Finding on 12 December 2026.** The integrated theorem in `Bound23.Final` has the intended graph statement. Every finite triangle-free simple graph with nonnegative real weights summing to one has a physical half of energy strictly less than $23/1000$. No unproved partition estimate, certificate validity, graph realization, or lower bound for a row occurs among its arguments. The proof uses compiled evaluation for finite checks. The stronger conjecture with constant $1/50$ remains outside this result.

This is an internal cross-check. The work consisted of a separate reading of the final implication, the Gram terms and the three quota chambers, followed by new arithmetic readers for those parts. For other price families this review checks their inputs, arithmetic and use in the final implication. The substantive reviews of the selection lemma and the higher-order projections are separate because their development overlapped with this review. A successful replay of the arithmetic alone would leave the graph implication unproved. No external peer review is claimed.

## Logical reconstruction

The energy used in `Erdos128.Definitions` is half the ordered adjacency sum. It counts every edge once. The compact box $0\leq f\leq w$ intersected with the closed hyperplane of mass $1/2$ contains $w/2$. Energy is continuous there. Thus the infimum in `Bound23.Minimum` is attained, including when some capacities vanish. The proof of `original` produces the occupation itself and requires no minimizer as an argument.

Suppose all halves cost at least $T=23/1000$. Put $\rho=2E(w)$. The proportional half costs $\rho/8$. Weighted Mantel gives $\rho\leq 1/2$. Hence $\rho$ belongs to the closed interval $[23/125,1/2]$. Every endpoint below was checked exactly, including overlaps. The support sets the interval for the Bernstein variable. The active interval is the subset on which the strict inequality is used. Replacing the former by the latter can change the certificate.

| Program | Active interval | Support | Slope | Terms | Least shifted gap in units of $10^{-30}$ |
|---|---|---|---:|---:|---:|
| A | $[23/125,2617/10000]$ | $[23/125,59/200]$ | −1 | 3,689 | 5068812992203249755495335 |
| B | $[2617/10000,59/200]$ | same | 0 | 3,531 | 49369467845148332737073 |
| C | $[59/200,157107/500000]$ | same | 0 | 340 | 271726434755294356785217490 |
| D | $[157107/500000,15763/50000]$ | $[59/200,15763/50000]$ | 1 | 2,069 | 920742420988389918447604 |
| E | $[15763/50000,3197/10000]$ | $[59/200,3197/10000]$ | 1 | 1,745 | 2261292016828215609641290 |
| F | $[3197/10000,1/2]$ | same | 0 | 1,634 | 8318074213990244907076596973 |

For a support $[l,u]$, the Bernstein probabilities at $(\rho-l)/(u-l)$ multiply the distribution of induced graphs on eight positions sampled independently with replacement. This is a probability law even at an endpoint, for a graph on fewer than eight vertices, and when roots coincide. The host cover is used only for triangle-free realizations. A permutation moves positions. It does not impose distinct sampled vertices. In particular there is no division by the probability of an individual pattern.

Write $a$ for the slope. At each host and node, rounding the signed charges **up** gives a strict upper bound below $10^{30}\min(a\rho)$, the minimum taken on the active interval. The weighted average therefore gives a sum strictly below $a\rho$ after rescaling. This is the conclusion of `Lanes.signed_sum`. On the other hand, `Accord.Main` gives a joint lower bound $a\rho$ for the three objectives, 1,078 guards and 304 links. This joint argument is essential because one objective and 133 links use negative multipliers. `Even.Result` gives a nonnegative sum for the 672 Gram terms. For all 10,951 remaining terms, the no-cheap-half assumption supplies the input to the graph inequalities on the relevant support. `Price.once` separately checks that exactly one of ten selectors covers each of these terms and that no selector covers a different group.

`Lanes.split_bill` and `Lanes.contradiction` make the two inequalities incompatible. In the final substitution, `Balance.partitions` supplies the two and three class inequalities to the selection lemma and `Projection.prices` supplies the remaining projection inequalities. Neither remains an assumption. The partition estimates have precedents in the work of Balogh, Clemen and Lidický cited in the articles. The Lean proof derives the required estimates locally. The separate theorem `outside` uses the first and last programs and the density bounds, including the endpoints $2617/10000$ and $3197/10000$.

For an unweighted graph of positive order $n$, multiply the occupation by $n$. Moving mass between two partially filled sites towards a site of smaller current weighted degree cannot increase energy. The quadratic remainder is zero or nonpositive, including when the two sites are adjacent. Each move makes at least one of the two capacities tight. With at most one partial site left, the full sites number $\lfloor n/2\rfloor$. Deleting the partial site cannot add an edge. `Universal.Integral` identifies this energy with the cardinality of the induced edge set. This proves $1000e(S)<23n^2$ for $n>0$. The separate weak statement covers $n=0$, where strict inequality would be false.

## Exact checks

`check_ceilings.py` reads the six compressed JSONL ledgers, the price index, the Lean input records, every block subtotal and the signed panel literals. For each coordinate $v$ and signed multiplier $n/d$ it recomputes the unique integer $c$ satisfying

$$(c-1)d<10^{30}nv\leq cd,\qquad d>0.$$

Direct signed Euclidean division avoids dependence on the packed arithmetic in Lean. All 13,626,760 coordinates agreed, of which 6,216,782 were integral before rounding. All 5,740 panel entries agreed. The check confirms the intended input for each term, the rounding direction and the strict gap. The displayed gaps are in the separation inequality and do not state a further uniform improvement in the sparse-half constant.

`check_gram.py` independently checks 48 types at each of 14 ordinates. Recomputing 1,372,952 matrix entries requires 133,664,468 integer products. Conditional on the ordered roots, the two wings are independent samples from the same law. A Gram factor therefore contributes a sum of squares of conditional means. To recompute its host coefficient, the reader fixes the order of the roots and splits the remaining positions into equal wings. It places the first free position in one wing, doubles by the verified symmetry of the Gram matrix and restores the orders within each wing. Independently it checks the 40,320 permutations and their inverses. All 275,520 individual host identities and 5,740 merged entries agreed.

`check_quotas.py` checks the root masks, capacities, common-neighbor requirements, the exact weights of the polynomial inequalities, and the factorization witnesses in all three cases. It reconstructs the polynomials by column inner products. There are 226 distinct tickets, comprising 160 on four roots and 66 on five roots. The latter have 102 uses inside higher-order projections. All 678 chamber identities and 226 envelopes agreed, covering 86,281 factor rows, 1,356 paired blocks and 72,421 witness monomials. The independent enumeration of four ordered root positions and two ordered pairs checks all 194,340 signed price coordinates. The two orientations of each pair give identical features, hence the factor four. A separate test checks 18,860 coordinates for 23 affine restrictions.

For the physical justification write $P,U$ for the initial and available occupations, $h=1/2-\sum P$, $m=\sum U$. The cases are $h\leq0$, $0<h<m$, and $h>0$ with $m\leq h$. Only the middle case needs division, with $x=h/m$. The endpoint inequalities use the two independent suboccupations of $P$. Their supports have no internal edges since positive occupations share a neighbor in the prescribed roots. Under the counterexample assumption both independent masses are strictly below $1/2$, so the retention denominators are positive. The middle test uses $P+xU$ and, for the central support, selection from $U$ or deletion from $P+U$. The latter two costs contain the factor $16/27$ in doubled energy. Compression of powers by $mx=h$ is valid only in the middle chamber. Signed moments use both $|h|\leq1/2$ and $|q|\leq1$. The feature means have the common factor $2\,\mathrm{gap}\,d^2$ for profile denominator $d$. Independence of the two pairs squares this factor. The remaining endpoint multiplier is nonnegative. For the shortened central interval the two coordinate ratios are $9607/12350$ for the four-root tickets and $9607/10130$ for rows restricted from D. These are distinct operations.

`check_controls.py` exercises 13 negative controls on fresh copies in memory, including changes to signs, denominators, rounded entries, inverses, Gram coefficients, matrix factors, capacity and envelope data. The expected failures occurred. These tests are diagnostic and provide no replacement for the proof.

## Trust and reproduction

The two roots are `Bound23.Final` and `Bound23.Outside`. `check_closure.py` follows source imports to the pinned library boundary and matches the input digests, source digests, object digests, dependencies, version, exits, resource limits and axiom reports in the build. Its `closure.json` preserves the literal terminal signatures and axiom outputs. The reviewed build uses Lean 4.21.0, commit prefix `6741444a63ee`, and Mathlib v4.21.0. It covers 2,878 local modules with 3,158 data inputs. There were 28 style or deprecation warnings in 17 modules. Every project module in this closure compiled successfully within the one-thread limit.

The whitelist consists of `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The last is present in all final results. It extends trust to the compiler and evaluation of the finite checks. There are 1,751 invocations of `native_decide` in 1,528 local files. Of 3,580 axiom printouts, 2,091 report the compiled dependency. These counts refer to checks and reports. Several can belong to the same mathematical theorem. Hash matching concerns this build. A fresh compilation is required to reproduce the proofs.

Use Python 3.12 and the standard library. Run the following in this review directory after extracting the universal proof bundle and the rational supplement, then compiling both roots. Set `SRC` to the Lean source directory containing `Bound23/`, `Even/` and `data/`. Set `SUPP` to the supplementary directory containing `prices.json.gz` and `terms/summands.json`. Set `BUILD` to the directory containing `obj/` and `receipts/`. The scripts accept absolute or relative paths. The rerun directory preserves the reference receipts.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
mkdir -p rerun
for k in ceilings gram quotas controls; do
  python -I -S -B "check_$k.py" --source "$SRC" --supplement "$SUPP" --output "rerun/$k.json"
  cmp "$k.json" "rerun/$k.json"
done
python -I -S -B check_closure.py --source "$SRC" --build "$BUILD" --output rerun/closure.json
cmp closure.json rerun/closure.json
```

An object mismatch should be investigated against the pinned toolchain and fresh build rather than normalized away. The readers parse the released source layout and are not intended for arbitrary Lean programs.
