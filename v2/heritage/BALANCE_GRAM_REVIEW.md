# Reconstruction of the seven-position Gram contribution

This note checks the nonnegative part of the linear combination used
in the fixed-mass argument. Its external point of comparison is the
computer-assisted proof accompanying Balogh, Clemen and Lidický,
[Lemma 5.2](https://arxiv.org/abs/2203.15764). The theorem verified here
does not take that lemma, the published table of products or any
semidefinite solver output as an assumption.

## The probability space

Let \(w\) be a probability weight on a finite simple triangle-free graph.
Sample seven independent vertices with common law \(w\). Coincident
images give valid samples and a zero weight presents no special case.
The first \(r\) positions carry a common ordered root,
\(r\in\{1,3,5\}\). The remaining positions form two ordered wings of
\(k=(7-r)/2\) slots each. Read only the graph on the root and one wing
at a time. No edge joining the two wings enters either index.

A selected pattern on the root fixes one integer matrix \(M\).
All other patterns cost zero. Each wing maps by the same rule to a
column. The Lean reader checks all entries of \(M=F^\top F\). Conditional
on a fixed root, let \(p_i\) be the probability of column \(i\). Independence
of the wings gives

\[
 \sum_{i,j}p_i p_j M_{ij}=\sum_\ell\left(\sum_i F_{\ell i}p_i\right)^2\ge 0.
\]

Thus the result is insensitive to the ordering of columns provided it
is identical on both sides. The graph sampled on seven positions is
triangle-free even when vertices repeat. Its unlabelled class has some
index in the list of 107 hosts. Permuting the positions preserves their
joint law. The sum over all \(7!\) permutations is therefore \(7!\) times
the expectation before symmetrization. There is no division by the
order of a host automorphism group.

## The integer ledger

The three root sizes use one, three and fourteen blocks, respectively.
The generator enumerates every admissible mask with ordered roots and
groups the wing masks by their least representative under a permutation
of the free positions. This gives 466 admissible masks and 353 columns.
The 18 factor tables require 8,609 inner products and 264,035 scalar
multiplications. Both orders of every off-diagonal entry occur.

The reference table uses unordered sets of vertices within each wing.
An ordered pair of such sets has \((k!)^2\) orders. The factor columns
have already incorporated \(6/k!\), equal to 1, 3 or 6 for one, three
or five roots. Hence the product of the square of this factor and the
multiplicity is exactly 36 in each block. With the common integer scaling
of 10,000,000 on each factor, the resulting scale relative to the
reference contraction is \(36\cdot 10^{14}\). The normalized ledger has
14,407 nonzero upper-triangle entries or 28,028 nonzero ordered entries.
The comparison includes all zero coordinates by equality of the sparse
maps. SHA-256 for the sorted normalized rows, one space between decimal
integers with a final LF after each row, in the local host order is
`08b094cb34cde7634e38595ef623f30fac5b016a87befe32c4326b48b35ed632`.
Sorting instead by the host numbering of the published comparison yields
`8e964b0801f3d6d399a99e4f3cd3bd0acc8a313e4054a185b4803b66d4862448`.

The Lean proof only needs nonnegativity and the exact resulting host
values. The correspondence to the reference ordering and weights is
a separate check. One Python reader recomputes 539,280 ordered host
permutations. A second reader instead chooses the left wing as a subset,
uses its complement as the right wing and proves orbit invariance by
enumeration before multiplying each contribution by \((k!)^2\). Both
recover the same 107 signed costs.


## Formal scope and replay

The proof in `Balance.Gram.Main` gives the following signature for every
finite simple graph, without any restriction on its density or degrees.

```lean
theorem paid {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ ∑ j ∈ Finset.range book7.size, (Balance.plain tf).P w j * (costs j : ℝ)
```

The graph argument and transfer depend only on standard foundations.
The enumeration of 5,040 permutation codes uses kernel reduction. Three
finite checks use compiled evaluation. They compare 18 matrices with
their factors and the 32 and 75 host costs in two consecutive batches.
The pure-kernel trials ran to the 59-second limit on the largest block
alone and on the first host alone. The linear unrolling for the two
batches is proved pointwise by definitional equality. The final output
of Lean 4.21.0 was

```text
'L128.Balance.Gram.paid' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

Rebuild `Balance.Gram.Main` following the formal distribution instructions,
then run the commands below from the directory containing `formal`.
Adjust the last script's location to the directory holding this note.
Both numerical reconstructions and the Lean proof use the local
host order. An optional check compares the multiset of all 107 host
profiles with the [authors' archive](https://lidicky.name/pub/10problems/anc_all.tar.gz).
All profiles are distinct, so the comparison recovers a unique matching
without any supplied permutation or table of original cuts. The optional
reader accepts a local copy with SHA-256
`acfe0d1b33f36e5b173a74eef6208f5ed77fb99c698b73be2f0b9dd2b4cc6e22`.
It reads only the text of the products table. No external program or
serialized object is loaded. The archive is not redistributed.

```sh
python -I -S -B formal/emit_balance_gram.py
python -I -S -B verify_balance_gram.py --formal formal
```

The receipt for this build covers 52 modules, including 12 dedicated
to the Gram calculation. Its source dependency key is
`c256dcd0c9d3e0c196f6c640e625855e84b2c47d39072969a93df8bd12248c91`.
The standard output is recorded in `BALANCE_GRAM_REVIEW.json`.
To reproduce `BALANCE_GRAM_REFERENCE_REVIEW.json`, supply a local
copy of the optional archive.

```sh
python -I -S -B verify_balance_gram.py --formal formal --reference anc_all.tar.gz
```

Both JSON files contain the literal axiom lines and local input digests.
The cut contribution and final contradiction require separate proofs.

