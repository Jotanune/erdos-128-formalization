# A cyclic square on eight vertices

Internal mathematical and editorial review, 12 December 2026. English and Spanish editions. This is an internal check of the arguments and specific artefacts, with computational and AI assistance. It does not constitute external peer review.

## Scope of the obstruction

The object is an eight-position exchangeable distribution on the triangle-free face. It does not claim a counterexample to a sparse-half conjecture. The crucial convention in both editions is to count the positions in the two flag copies **before** simplifying a square. The separating functional is itself obtained from a square with cancellations. A broader test class that allowed such cancellations from the start would already contain this inequality.

I separately reconstructed the example from the four integer arrays. The neighbouring report on the eight-position law gives the algorithms, the outputs for all blocks and a self-contained second checker. The SHA-256 of the common input is `0f21e693306334b6a148f55d0ae47aa5793370cd58bb929fca6d3744835f9066`. I also ran the two programs printed in the paper in an isolated copy with Python's isolated and no-site options. The logs here use the same inputs as the reviewed source archives, checked byte for byte. The independent computation sums 16,531,200 permutations. The paper's implementation counts them after collecting equal terms.

## Mathematical checks

I tried to invalidate the directed centring identity by reversing the two leading arguments. This fails on 375 of the 388 labelled triangle-free words, while all 388 centre correctly in the stated orientation. Keeping the first argument fixed is essential. For independent finite draws, averaging over the last endpoint of a directed two-step walk annihilates each consecutive product, even at coinciding images. The remaining three mixed terms agree by cyclic symmetry. The coefficients in the expected square are therefore 1, 3 and −6. The smaller private groups contribute 7, 8 and 8 positions respectively. The two variants with extra exposed roots also have these counts after conditioning. The limit argument from an arbitrary exchangeable array is valid because the uniform resample has a collision probability bounded by 28/n. The expected cost changes by at most twice its supremum times this probability. This deals with mixtures without assuming independent disjoint subgraphs in a general extension.

For the concrete law, additional confidence comes from comparing the three reduced orbit counts 1,680, 1,120 and 3,360 against direct enumeration. Multiplication by 3,360 gives coefficients 2, 9 and −6. All 410 entries agree. The largest absolute coefficient is 164629819036825890290594240 and the normalized expectation lies strictly between −23/10⁸ and −22/10⁸. The proof of disjoint-set independence first checks the three product tables and then uses invariance under the product of the two label permutation groups. The latter step prevents mistaking unlabelled independence for labelled independence.

For the common-root tests, adjoining an unused root to a configuration of odd root order and summing over its refined root type is legitimate for unnormalized expectations. Private groups can separately be averaged over internal permutations. This uses two independent permutation actions on labels, without assuming probabilistic independence of the flags. The multiplicity of the private groups is the square of a factorial. In particular a trivial-root block must have rank one here. The exact ranks, grouped by the four even root sizes, are 1, 82, 601 and 984. The exhibited null directions use the 2+6, 3+5 and 4+4 product identities, with the incidences on the unused private site belonging entirely to the other side of a 2+6 split. Selection of non-pivot coordinates gives a vector-space complement. The omitted subspace is genuinely in the kernel because the matrix-vector products vanish. The proof does not assert a spectral gap on the full singular blocks.

The integer Schur recursion in the article bounds each complement from below. Flooring a signed entry incurs an error of magnitude less than one even in negative entries. Subtracting the current dimension from the diagonal pays for the worst possible quadratic-form error. Each of the 1,668 pivots tested positive. The second verification uses integer congruences and diagonal dominance independently of that recursion.

## Local dimensions and radii

Möbius inversion commutes with the label action. Factorizing the non-induced moments on each component is equivalent to disjoint-set independence, by inversion on each set. The connected nontrivial triangle-free type counts 1, 1, 3, 6, 19, 59 and 267 sum to 356. Fixing density removes one coordinate. The moving null vectors remain independent on the same pivots near the example, so the 355-dimensional relatively open statement survives a possible change in the three-vertex path probability. The quantitative ball instead fixes the entire marginal on four sites. It fixes the first five connected coordinates, freezes the null vectors and leaves at most one free factor per moment, giving an affine section of dimension 351.

The order-eight normalized matrix of a single type has entry sum at most one for a prescribed labelled root pattern. Thus a change in its probability vector of ℓ¹ norm below 2⁻⁶⁰ is less than the certified gap on every chosen principal block. It is also less than the minimum mass and the normalized sign margin. In connected coordinates the column for a component of order n has one signed subgraph vector for each placement, tensored with a fixed probability distribution on at most three sites. The independent all-permutation count gives maxima for the four column bounds of 107520, 645120, 10321920 and 82575360. At order eight the sign for each aggregated type is constant over contributing placements because it only depends on the edge counts. The last norm is therefore attained. There is no claim of an explicit uniform radius for the larger moving-kernel family.


## Formal and editorial scope

I checked the statement and proof of `L128.Helpers.eight`, the intermediate expansion `tr_product` and square identity `eight_square`. The Lean source has SHA-256 `1dd6e36d5744b4fc0ff0df583dc8e37f11a743785e40ad0a9dc92d74375ad8e4`, and the Lean 4.21.0 receipt gives the following literal reports.

```text
'L128.Helpers.tr_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Helpers.eight_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Helpers.eight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Cyclic invariance in the leading triple and the four-term pointwise identity suffice in Lean. The hypotheses in the article imply them. These declarations prove the finite inequality for arbitrary normalized real weights. The exact law, its spectrum on chosen coordinates, the passage to the infinite model and the dimension argument are separately justified in the paper and its ancillary computations. The article correctly delimits the formal claim.

I checked the relevant argument of [Lauritzen, Rinaldo and Sadeghi, Section 5](https://arxiv.org/pdf/1709.03885), including the use of connected coordinates and the pre-existing nonextendibility examples. I checked the bibliographic metadata of the cited journal articles and the [Diaconis–Janson preprint](https://arxiv.org/abs/0712.2749). The first draft lacked an important related reference on the reduction to even root counts. The revised versions explicitly credit [Eriksson's working paper of 9 December 2026](https://airr.science/papers/ARR-2026-69CM1MJ5NF87CAZG/) on inducibility in graphs without an induced bull or house. Its setting and the additional constraints on the present law are distinguished. The paper makes no unqualified priority claim.

Both versions match on six sections, 19 numbered labels, 21 displayed blocks and seven citations. I checked the sole author, the commented personal declaration, the rendered pages, the language of titles and displays, the contents of both source archives against the compiled inputs and the clean-build byte match recorded by the typesetter. Two overfull lines of the earlier Spanish layout were fixed before this check. The files listed in `paper.json` are the final reviewed editions, eight pages in English and nine in Spanish. Both include the same integer arrays and independent reproduction commands.

**Verdict.** Favourable for the two stated results and the stated scope of formal and exact computational verification. No inference about the value of a physical sparse half, all possible semidefinite tests or existence of a finite extension to any particular larger order should be added on the strength of this example.

