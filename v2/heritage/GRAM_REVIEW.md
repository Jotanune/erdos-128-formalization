# Even-root Gram contribution at the level of physical graphs

This is an internal reproducibility check. The formal statement in
`Even.Result` is the nonnegativity of the aggregate of group 3 for
**each of the six programs**, on its own active density slab. The only
graph assumptions are a finite vertex set, a simple triangle-free graph
and nonnegative real weights of sum one. The measure samples with
replacement, so zero weights and coincident images need no exclusions.
The lemma is one component of the bound on sparse halves. The other
families of rows, coverage and terminal negativity are separate results.

## Mathematical checks

For each root count \(r=0,2,4,6\) let \(k=(8-r)/2\). Sample \(r\)
independent roots and then two conditionally independent ordered
\(k\)-tuples, each with the same product law. Given the roots, the same
map sends either extension to an integer vector \(F\), determined only
by edges on the roots and that extension. It never uses an edge joining
the two tuples. For every coordinate of the certificate the inner product
of the two vectors has conditional expectation
\(\langle\mathbb E F,\mathbb E F\rangle\ge 0\). A missing feature maps to
zero. This also covers a missing root type. The factor and kernel tables
must agree entry by entry in integer arithmetic before this argument
applies. Lean proves the conditional argument in `Even.Tables`,
`Even.Deck` and `Even.Sample`.

The proof of `Deck.Valid.transfer` in `Even.Transfer` averages over
all permutations of eight positions, using the isomorphism chart of
the sampled graph. A permutation acts on the **positions**, including
when several images are equal. `Even.Perms` verifies a bijection for all
40,320 permutations. `Even.Fast` proves that a single unrolled extraction
of the 28 bits returns exactly the four root contributions. Lean checks
the aggregate for each of the 410 host graphs, a total of 16,531,200
ordered relabellings. `Even.HostResults` concatenates 30 contiguous ranges.
The 14 signed entries associated to one host are simultaneously
accumulated with a bias of \(2^{96}\) in base \(2^{128}\).
`Even.Word` proves the bounds excluding carries. At the end one removes
\(4\cdot 40320\) biases per coordinate.

Finally `Even.Totals` and `Even.CheckPrices` compare the totals in the
original signed rows with the computed vector, using the common
denominator \(40320\cdot10^{20}\). The comparisons are exact at all
14 Bernstein nodes and 410 hosts. Positivity on the closed slab follows
from nonnegative Bernstein weights there. This is a proof **for the sum**.
It does not require each individual coefficient of the host expansion
to be nonnegative and it does not assert such a sign.

## Data provenance and computational trust

The certificate contains 48 root blocks at each of 14 nodes, giving
672 block occurrences and 23,660 integer squares. There are 1,372,952
ordered entries in their dot-product tables. As a separate data audit,
`emit_even.py` re-expresses each of the 672 individual rows before
aggregation by node. It takes unordered extensions and inverse ordered
root maps. The multiplicity is \(2(k!)^2\), from interchanging the
extensions and permuting each internally. It compares all 275,520
individual host entries. The historical data, row tables and code
digests are recorded in `data/even/index.json`. This extra correspondence
test is written in Python. The formal proof checks the aggregate against
the program rows directly and uses no assertion of correctness for
the Python generator.

The binary elaborators produce literals and ordinary decoding terms.
The sample law, squares, symmetrisation, coefficient transfer and
no-carry argument use standard Lean foundations. The large finite
checks of permutations, dot products, host totals and program prices
use `native_decide`. Accordingly the final lemma trusts compiled evaluation
through `Lean.ofReduceBool`. Pure kernel reduction exceeded the individual
build budget in trial checks. The accompanying JSON lists all direct
uses, imported modules using compiled evaluation, literal axiom queries
and SHA-256 digests of the local closure. This is an internal audit,
without any assertion of external peer review.

## Replay

Using Lean 4.21.0 and the pinned Mathlib environment of the distribution,
run `bash formal/replay.sh Even.Result`. Then run
`python -B verify_even.py --formal formal` with Python 3.11 or later.
A clean build should use a fresh object directory. The script audits the
resulting compilation receipts and dependency hashes. Build durations
and object hashes may depend on the environment. Compare sources, data
and the axiom output for the mathematical content.
