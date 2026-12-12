# Low density and adaptive selections

## Decision and scope

Favourable internal mathematical and editorial assessment of the two editions of *Adaptive selections and sparse halves in triangle-free graphs of low density*. The proof establishes the strict implication
\[
  \beta\ge b\ge1/50 \quad\Longrightarrow\quad
  \rho>(7751/800)b .
\]
The graph may have zero vertex weights and fractional edge intensities. The matrix must be symmetric, have entries in the unit interval, have zero diagonal and have triangle-free positive support. The finite corollary assumes positive order and includes odd orders. Its upper limit on the unordered edge count is \(7751n^2/80000\).

The assessment reconstructs the mathematical argument, the exact finite certificate and the separating example. The reader was written separately from the article readers. Its implementation uses neither their functions nor third-party software. The assessment was assisted by AI within the project and has no status as external peer review. The reviewer also worked on the earlier fixed-mass formalization. That contribution is taken here as an explicitly identified dependency. Independent review of the adaptive-selection article does not amount to separate review of that earlier contribution.

## First contact and change of profile

For every current subweight \(Q\), the row with entries \(A_{ij}Q_j\) is a subweight of \(Q\) supported on an independent set. This uses the bound \(A_{ij}\le1\) even if an entry is strictly between zero and one. For each partial removal the quadratic correction vanishes. Loss is therefore exactly the removed mass times its mean degree in \(Q\). Symmetry gives \(\int U=\int (s-d)^2\) by transposition against \(Q\), without squaring an intensity.

In the initial segment the least failing mass is above \(1/2\) under the strict half hypothesis. Scaling down from a strict failure would contradict minimality. Removing a positive coordinate infinitesimally gives \(s_i\le\phi'(y)\). Since \(K(1/2-K)<2b_0\) and \(K<1/4\), \(k<d\) throughout. A long row can lose any mass \(k\). The set with positive excess \(X\) inside it must have mass \(c_i<k\). Removing it first gives
\[
   (s_i-k)\sum_j B_{ij}(X_j)_+ < (k-c_i)(-U_i).
\]
The formula holds also at \(s_i=k\), since then \(U_i<0\). Restoring the short rows on the right decreases this sum. The transposed weighted sum gives the factor \(k+dk/x\) in the denominator of the bound on \(R_*\). There must be a short row of positive \(Q\)-mass, since otherwise \(\int U<0\). The zero-degree row contributes exactly zero. The inequality for the mean becomes strict because \(F>0\) forces at least one short row with positive degree.

For the auxiliary function \(n\), the integrated mass is \(s\) and its mixed moment with \(X\) is \(F\). On the short rows \(X<0\). In the integrated square on the long rows the linear \(tnX\) term thus uses a lower bound of \(tF\), and the quadratic term uses \(n^2\le n\). The two variance inequalities imply
\[
  2t(F-sr)-st^2\le yr^2,\qquad
  F\le (s+\sqrt{sy})r .
\]
The choice \(t=0\) when the optimal unrestricted \(t\) is negative is legitimate. In increasing \(k\) at fixed \(k-s\), \(d'=d/x<1\), \(x+s\) remains fixed and \(d/k\) decreases. The sign of the derivative in \(F\) follows from \(4f(s)<sy\le\ell^2\). The required strict inequality at \(K\) has nonnegative sides before squaring. Its negation is the first polynomial test.

At the join the short expression is larger than the cubic. The least failure of the combined strict estimate exists by upper semicontinuity. Contact follows by continuity from the left. The cubic tangent is evaluated even outside the range of the cubic piece. Only its polynomial values are used there. The second derivative along the segment from \(x\) to \(d\) is bounded below by \(2+2v-3c\). At \(x=k\) either removal has the same cost. A positive degree on the support gives a strict contribution to the integrated contradiction. The five strict polynomial tests are on compact domains, so a common sufficiently small scaling of both profiles preserves the required signs. In particular only these strict scalar tests are perturbed, never the numerical certificate.

The independent reader interpolates the cleared polynomials in the Bernstein basis by exact rational elimination. The degree bounds are \(6,3,6,(9,3),12\), obtained from the displayed formulas by clearing the factors \(y\) and \(1/2-u\). It also checks unused interpolation points and, for the tensor, a separate \(10\times4\) grid. The positive leaves number \(8,1,2,32,1\). Their least coefficients are in `independent.json`.

## Complementary selections, pricing and sampling

Use the fixed-mass result with \(M=(1+y)/2\) and \(t=y/2\). The expected internal cost is at most \(2y^3/(27(1+y))\). In this step the simple support graph proves an upper bound after decreasing intensities. The expected cross cost must instead use the actual matrix. It is
\[
  \frac{y}{1+y}(\rho/2-E(W)-E(V')) .
\]
This holds with overlapping subweights. The selected vector is dominated by \(W\) so its addition to \(V'\) is admissible at every site. Comparing with the deterministic fraction yields the two light-side terms, including \(4y^2/27\). Both coefficients of the prices are nonnegative because \(|L|\le 1/2\). Signs at \(y=0\), \(2K\) and \(1\) are covered by closed intervals. The singular expression with denominator \(1-y\) is used only up to \(2K\). The two long-range estimates hold at the join as lower estimates.

For each sign, fixed estimate and filling rule, multiplication by the stated positive factors yields degree at most five. The independent computation accepts 334 distinct price tuples on 5,693 terminal intervals, to depth 23. The distinct price for the example uses the larger parameter \(969/5000\) and needs 17 intervals to depth 7. These two parameters are kept separate.

Repeated images of positions are allowed. A new pair of positions uses a fresh coin even if its images have previously been seen. The bit between free positions has conditional mean \(A_{ij}\) once their two images are fixed. The signature coins of the two free positions are then independent. Equal images force the mutual bit to vanish. Consequently \(F\) is an ordered measure and \(\mathbf 1^\mathsf{T} F\mathbf 1=\rho\). The factor \(1/4\) in the symmetric atom is consistent with the half-energy convention \(E(f)=f^\mathsf{T}Af/2\).

The adaptive charge is justified after conditional expectation. Its curvature majorant is nonnegative in expectation and dominates the quadratic coefficient. It need not have pointwise nonnegative entries. Multiplication by \(Q^2+P^2\) and completion of the square leave a nonnegative curvature correction, including the case when both forms vanish. Root events of mass zero are multiplied in without any conditional division.

## Eight positions and a negative control

The reconstruction starts with unlabelled triangle-free hosts in the specified canonical order. It chooses the root subset first and then all canonical orderings of that induced graph. It constructs extension columns by restricting hosts to the roots and one free block. Every permissible one-block extension occurs, since the unused positions can be isolated. The resulting 1,690 columns split as \(7+91+608+984\). For each template the pairing count includes both block orders and both internal permutation factors. The extra template orbit factor is used only to check the total \(8!\) per host and root size. The density rows use unordered complementary pairs directly. Their common positive multiplicities disappear under row normalization.

The reader evaluates 717 six-root choices, 1,153 fixed four-root choices and 419 adaptive choices. It recomputes 76 density rows and 48 integer Gram blocks. For every summand, both upper approximations are formed separately by Euclidean division, including for negative numerators. The \(2{,}413\times410\) contributions yield the unique maximizing index 402 in both grids, with maxima
\[
  -419607095236,\qquad -419607095666135867247439.
\]
The coarse totals agree entry by entry with the stored vector. Neither that vector nor the numerical fit is used to establish a sign.

For the first lower-density row the independent count gives \(25m_H-4n_H\), supremum norm \(147\), empty-host value \(-112\). Reverting the weight \(760510742\) to \(25510742\) changes each coarse total by an exact integer. The pre-correction totals fail at precisely one host, the empty graph, by \(4981761850967\). The statement uses the corrected list throughout. The certificate is strict at \(R\). Replacing the matrix by \(A/(50b)\) for \(b\ge1/50\) preserves the allowed intensity interval and scales the energy and density equally. No support relaxation is needed in this reduction.

The example was checked by fraction-free elimination in the opposite order from the manuscript. All sixteen leading principal minors of the positively rescaled symmetric test matrix are positive. The quotient for the adaptive rule agrees exactly with the displayed negative rational, and its denominator is positive. Separation is only from scalar multipliers at the specified base decision and price on an exchangeable law. There is no claim of graph realizability or of separation against every possible decision.

## Editorial and verification record

Both source packages contain identical mathematical fragments, label and citation sequences, and ancillary files. The 448 extracted mathematical fragments include inline formulas as well as formulas in environments. The editions have eight matching statement and proof pairs, 38 labels and 13 bibliography entries. The recorded clean compilations have 12 pages in English and 13 pages in Spanish, no reported missing citations or references and identical rebuilt PDF bytes for each language. The contribution distinguishes general restrictions from earlier parity, regularity, colouring and minimum-order restrictions. The stated earlier constants agree with the cited public notes by AminAhantab, connoranderson, qper74 and the three cited comments by faddat. These comparisons concern stated claims and do not certify those other proofs.

## Ordered coefficients and Lean statements

The directed calculation rounds each linear charge before averaging. A positive rowwise change of scale cancels from the charge and its denominator. For the six-position density rows, counting only root subsets omits the factor \(2|\operatorname{Aut}(T)|\). The independent reader restores that factor for each template and checks the resulting equalities on all 410 hosts. It then groups identical charges, rounds once for each distinct charge and restores its multiplicity. Gram products are already integral on the common scale \(D=8!\,10^{20}\). The sum of rounding errors per host is bounded above by the number of nonzero linear contributions, strictly so whenever that count is positive. Every host has positive count. The reader counted 687,491,816 such contributions with multiplicity. Comparing all totals against the independent 30-place upper sums gives the unique maximum \(-1691855809724515200\) at host 402. Its degrees are \(0,0,1,1,1,1,1,5\).

A separate decoder checked the 93 binary input files against the article. All 48 integer factor arrays agree after transposition. All 98,068 matrix entries agree with their column products. It verified 2,551 admissible flag addresses, the exact 334 rational tariffs, 76 density charges, 717 six-position and 1,572 four-position purchases, including their 71,040 mask entries and scale ratios. The 66,979 cached coordinates in the 45 charge tables all occur in the independent reconstruction. Using those tables in the orbit sums recovers exactly the same 410 integers as the direct calculation from the article. The compact JSON SHA-256 for their ordered vector is `448667ada10b2c21878eeba8d58c33b25a8ce98835fa03e547b9ef36a4521e7a`.

The formal bridge starts with `L128.Balance.selection` on the simple support graph and nonnegative capacities of positive mass \(M\), \(0\le t\le M\). In `L128.Tariff.transfer`, the signed occupation \(p\) ranges over the whole box \(-w\le p\le w\). Exchanging \((w+p)/2\) and \((w-p)/2\) when the mass of \(p\) is negative uses the opposite tariff inequality. The mass-zero case is covered. `L128.Tariff.rates_valid` derives both signs for the full list and supplies `L128.Density.certified`. Membership and equality of rational coefficients are checked for every purchase. Conditioning on the sampled roots pays the charges and Gram forms. Coin assignments to unordered pairs are permuted along with sample positions. This remains valid when vertex labels coincide. An unsuccessful cache lookup cannot pass the signed test. `Data.checked` and `Data.all_negative` in the density namespace discharge the data and strict-sign premises. The resulting integer orbit sum is at most \(-1\) at each possible sample, contradicting nonnegative expectation.

I checked all six terminal statements under `L128.Density`. The graph-based `weighted` permits a triangle-free support containing every nonzero matrix position. In `intensities` the quantified triangle condition permits \(i=j=k\) and enforces a zero diagonal. Dilation by \(1/(50b)\) applies only to the entries of the matrix. `physical` and `simple` give strict half bounds on the closed density interval, `original` recovers the implication in the simple weighted notation and `ordinary` uses floor division and the integer edge condition above. None of these terminal statements takes an external graph inequality, row truth or certificate identity as a premise.

The 441-module local import closure matches the archived sources, input hashes, receipts and objects under Lean 4.21.0. There are 729 axiom reports, 79 involving compiled evaluation, and 52 calls to `native_decide`. The six terminal axiom reports each give `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`. Nine modules emit linter or deprecation diagnostics. The check of these receipts is distinct from a clean rebuild. The separate separation example remains an exact rational computation outside the formal proof.

## Reproducing the review

The six mathematical fields of the primary archive preserved in the article are listed in `provenance.json`. Their common digest is computed on UTF-8 compact JSON with sorted keys and ASCII escaping. The ordering map for six roots is an additional public field checked by the reconstruction. Solver metadata was not used. Independent reconstruction uses only Python 3.11 or later and its standard library. Run the following in this review directory with either edition's `anc` folder extracted. Set FORMAL_SRC to the directory containing `Density/Main.lean` and FORMAL_BUILD to the completed build directory containing `obj` and `receipts`.

```sh
python -I -S -B independent.py PATH_TO_ANC
python -I -S -B check_directed.py PATH_TO_ANC
python -I -S -B check_tables.py PATH_TO_ANC FORMAL_SRC
python -I -S -B check_editions.py EN_SOURCE.tar.gz ES_SOURCE.tar.gz
python -I -S -B check_formal.py --source FORMAL_SRC --build FORMAL_BUILD --output FRESH.json
```

Compare the first four JSON outputs with `independent.json`, `directed.json`, `tables.json` and `editions.json`, respectively. Compare `FRESH.json` with `formal.json`. The table check uses the supplied `directed.json` as its target vector. The scripts execute no code from the articles or formal source directory. Verify the review files with `sha256sum -c SHA256SUMS`.
