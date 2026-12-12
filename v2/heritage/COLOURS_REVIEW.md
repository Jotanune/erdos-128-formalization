# Three-colour certificate and formal proof

The weighted implication is strict. For a finite symmetric intensity matrix \(A\) in \([0,1]\) on a properly three-coloured triangle-free support and any nonnegative probability weight \(w\),
\[
 \beta(A,w)\ge b\ge1/50 \quad\Longrightarrow\quad
 \rho(A,w)>50b\cdot4859/20000 .
\]
Here \(\rho=w^\top Aw\) and a half costs \(f^\top Af/2\). Proper colouring forces zero diagonal, including at a site of weight zero. This statement concerns a restricted class and density range. The general sparse-half problem remains open.

## Formal scope

The named conclusions are in `Colours.Main`. The first allows a larger simple support graph and the second constructs the support from the nonzero entries of the matrix. The conditions on support and colours include sites of weight zero. The third gives a physical half of strictly smaller cost than \(1/50\) at density at most \(4859/20000\). For simple graphs the fourth gives the half directly and the fifth handles \(n\ge1\), \(\lfloor n/2\rfloor\) vertices and \(40000e(G)\le4859n^2\). The expectation proof only needs nonnegative weights. The integrality step uses transfers until at most one site is partly occupied, then discards that site.

The physical implication is built from the following steps.

1. Monotonicity under replacement of positive intensities by one and the independent completion estimate force independent weight at most \(2/5\). Two-colour exchanges and a common quantile for each starting vertex produce the inequalities at the actual graph, including both the sufficient and insufficient residual mass cases.
2. The sampling law includes a fresh independent coin for each unordered pair of positions conditional on its vertices. Permuting a view permutes these coins as well. If sites coincide, active bits still have to lie on the support. No injectivity of the sampled sites and no conditioning by a positive lower bound on a type probability are used.
3. Prefix tests, selectors and conditional squares give nonnegative expectation for each colour permutation. The finite checker sums all \(6!\,3!=4320\) position and colour permutations per representative. It first collects the affine coefficients for a fixed first position across all deletions and maximizes afterwards. The article reader takes separate maxima for each deletion. Subadditivity of the positive part makes the combined test at least as strong.
4. The strictly negative score for every proper coloured view contradicts the preceding expectation inequality. The input \(b\) is handled by scaling \(A\) by \(1/(50b)\). No expectation identity, row validity, certificate or final sign is a hypothesis of the five exported statements.

## Finite reconstruction and correction

The source witness is `density4859.json.gz`, SHA-256 `69798ebd6f99016a9bea3df3ee62c8cd5341e4e6268847150650eb3b78ccd973`. There are 1,189 table entries and 66 Gram blocks with 1,051 integer factors. The Gram matrices have 22,879 entries, or 25,047 including the extra zero coordinate per block. The independent Python check inspects 795,097 scalar products of factor entries with padding. The labelled counts are 24,273 at order five and 622,995 at order six. Refining 38 six-site graph types by \(3^6\) colour assignments leaves 5,499 proper refinements, covered by 307 representatives. This yields 1,326,240 ordered evaluations.

An early formal implementation charged the density once per permutation but summed the test terms without converting their specified sum to an average. The empty view already gave a positive score, \(20986020915712904770373952000000\). The implementation now multiplies each test term by 4320 before adding the density charge. This is forced by the paper's normalization, in which the edge indicator is averaged and the test terms are summed. The original witness, graph hypotheses and target threshold are unchanged.

The independent check and the second internal review both give a strict improvement of the combined comparison on 292 of 307 representatives. The least resulting density bound is the same in both calculations,
\[
 \frac{75923191985862962907}{312500000000000000000}.
\]
It exceeds the target by \(1316985862962907/312500000000000000000\). The maximum signed integer in the corrected comparison is \(-364120251391984527360000000\). The auxiliary witness `density607.json.gz` in the paper is checked separately by the integer reader. The formal theorem uses the second witness only. Its terminal claim is a strict sign for every view, not an equality involving the rational minimum.

## Reproduction and trust

After following the distribution's toolchain setup, the formal replay target is `Colours.Main`. Its 170-module dependency closure contains 98 dedicated modules and 72 shared modules. The 82 literal files under `src/data/colours` can be regenerated in an isolated copy of the formal project. The scripts take no solver input.

~~~sh
python -I -S -B emit_colours.py /path/to/density4859.json.gz
python -I -S -B emit_colours_orbits.py
python -I -S -B emit_colours_signs.py
~~~

For the accompanying independent checks, run from the directory containing the review scripts.

~~~sh
python -I -S -B verify_colours_data.py --formal /path/to/formal --witness /path/to/density4859.json.gz
python -I -S -B verify_bridges.py --formal /path/to/formal Colours.Main
~~~

The outputs are `COLOURS_DATA.json` and `COLOURS_LEAN.json`. The latter records original source hashes, dependency keys, data digests and the printed axiom reports. The root key is `ad302e76aa509f5f601ef36bc8befde3f92980ce77a52f668f585c9b89d17ad6`. Object digests and times are properties of the recorded build.

Compiled Boolean evaluation occurs directly in 54 modules. It checks the matrix products, the refinement and orbit lookup and the 52 batches of terminal signs. Trials by kernel reduction on one large product and on the orbit table exceeded 30 seconds. The sign routine on a batch of six failed to reduce by kernel evaluation in the initial trial. The order and colour permutations are certified separately by kernel reduction. The expectation and graph arguments contain no compiled oracle for a mathematical implication. Lean's trust base for the final conclusion nevertheless includes compiled evaluation. Here is the literal output from the five declarations.

~~~text
'L128.Colours.weighted' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.intensities' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.physical' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.simple' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.ordinary' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~

This is an internal verification report. The article compares the strict argument with the earlier public non-strict bound announced by faddat (OAI Astra) through open-math-agents. It makes no priority claim for the density range or the weighted non-strict extension.
