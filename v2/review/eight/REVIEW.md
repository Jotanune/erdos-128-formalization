# Internal review of the obstruction on eight positions

12 December 2026. **Favourable for the finite obstruction.** I tested whether the proposed law can be a marginal of samples from a graph, or of a random mixture of such samples. I also checked the restrictions it is asserted to pass. The finding concerns a separation between conditions on laws. It gives no bound on a sparse half. This is AI-assisted internal reconstruction, not external peer review.

## Reproduction and data

Run `python -I -S -B eight.py` with Python 3.10 or later in this directory. The sole input is `eight.json`. Compare the parsed output with `verified.json`. Use assertions. The script does not read the latter file or import any other verifier. It uses no numerical solver. Its Gram matrices are tested by integer congruence, independently of the Schur bounds of the article checker.

I extracted the 410 primitive masses from the gzip record of SHA-256 `310030fbeaa367aad14dcb469e4de46a3753191e45114c2f7126dc1d0c79bded`, and the sole decision and its 410 scores from the gzip record of SHA-256 `080bf8874dd2196d6aeaf2a259a0eaf0576cba1441d6165a9ec8ff43f9e50fa7`. No floating point field or claimed verification status enters the calculation. The resulting input has SHA-256 `0f21e693306334b6a148f55d0ae47aa5793370cd58bb929fca6d3744835f9066` and matches the article attachment byte for byte.

## Distribution and dissociation

Write $N=\sum x_i$ and $D=8!N$. All masses are positive, have greatest common divisor one and satisfy $2^{60}\min x_i>N$. I grew all types by allowing every independent neighbourhood of each new vertex. The file order uses degree, then the sorted degrees of the neighbours, then the smallest lexicographic-pair word in the remaining permutations, with the first bit least significant. Within a flag, the first $k$ sites stay fixed, and the private sites are sorted by incidences with the fixed sites and then degree, breaking ties by the least word. The internal order used in the test after reading the file differs from these conventions. It puts the pairs ending at each new vertex last, so initial restrictions can be read by taking low bits.

Each of the $410\cdot8!=16\,531\,200$ assignments contributes $x_i$ to one cell of each disjoint table. The second word is read in reverse vertex order, which only permutes its labels. With $A$ the table and $r,s$ its margins I checked $DA_{ij}=r_i s_j$ for **every** pair of labelled words, including impossible words. The numbers of positive cells out of the totals are $11578/65536$, $2716/8192$ and $1681/4096$ for splits $2+6$, $3+5$ and $4+4$. One position has a deterministic graph. The distribution is invariant under every permutation by construction. Thus smaller disjoint sets follow by summing out unused sites. Independence across more than two sets follows inductively by viewing all but the first set as a single event and ignoring their intervening edges. The density of the ordered edge is $343/1250$. The probability of an induced two-edge graph on three named positions, allowing all three possible centres, is $113237133/500000000$.

## Which squares pass

For each root type I fixed **one labelled** graph with the least internal word among its orders. I retained precisely the complete permutations inducing that graph on the ordered roots. A pair of private groups records no edges from one group to the other. The basis for each group is the set of its orbits under private permutations only. A function of private labels can be symmetrized independently in the two groups, because the two permutation actions preserve the common roots and their joint distribution. The mixed products are unchanged by this symmetrization. For each root number I checked that summing the block masses weighted by the number of labelled root representatives gives $D$.

This covers a square of any linear combination of flags with a common set of $k$ roots and at most $m$ private sites per flag, **when $k+2m\le8$ before any cancellation**. Smaller terms can ignore extra private sites while averaging over their order. A noncanonical root labelling is a simultaneous change of coordinates. For odd $k$, add one unused root, let the functions ignore it and sum the unnormalized forms over its possible adjacency patterns. The even calculation proves each summand nonnegative, so the odd form follows. For $k>6$ there are no private sites and only squares of observable functions of the roots remain. These arguments give no assertion about every nonnegative polynomial whose expansion happens to simplify to eight positions. In particular the cyclic construction below couples different root sets.

There are 48 matrices, with a total of 1690 rows. The block with no roots is a rank-one product by the disjoint calculation. For two roots and each possible incidence mask of one free vertex, sum $1250e-343$ over the three choices of private pair, multiplying by the mask indicator on the leftover site. Each summand is orthogonal to the other group by $2+6$ dissociation. Add the contrast $500000000\,1_{\#E=2}-113237133$ on the free triple, using $3+5$. For four roots take the edge contrast on the remaining private pair, again by $2+6$. All these vectors are constant across the affine section with the four-site law fixed. I verified the integer annihilations and pivot independence. The respective nullities are 6, 5 and 4 for the first three blocks, one for each of the seven four-root blocks, and zero for all 38 six-root blocks.

For each integer matrix $M$ I kept the principal submatrix $A$ on the coordinates outside the kernel pivots. My independent sign check forms $S=2^{60}A-DI$ and selects an integer lower triangular $U$ with diagonal $2^{156}$ by approximate orthogonalization. The selection rule needs no error estimate. The verifier checks the **exact** inequalities

$$
(USU^\top)_{ii}>\sum_{j\ne i}|(USU^\top)_{ij}|.
$$

The form is strictly positive by $2|z_i z_j|\le z_i^2+z_j^2$, hence $S$ is positive definite as $U$ is invertible. Every vector can be moved into the kept coordinate plane by adding a vector of the exhibited kernel. If the original vector is perpendicular to that kernel its norm cannot decrease. Consequently every nonzero eigenvalue of $M/D$ exceeds $2^{-60}$ and the displayed kernel is exact. The total rank is 1668. This proof uses neither a floating point eigenvalue nor a tolerance.

## Dimension and radii

For a fixed labelled graph $F$ let $t_F$ prescribe its edges while ignoring all other pairs. The edge-presence transform is triangular with invertible diagonal on exchangeable laws. Its inverse is inclusion-exclusion over missing edges, with terms containing a triangle equal to zero. Dissociation is equivalent to multiplying these moments over connected components. The converse follows by expanding the absent-edge indicators within each of the disjoint groups separately. The connected nontrivial type counts at orders two through eight are $1,1,3,6,19,59,267$. This gives 356 free coordinates before fixing any marginal. Exactly five are fixed by the four-site law. At most one component of an eight-site graph has more than four vertices. The restricted parametrization is therefore affine in the remaining 351 coordinates. With only edge probability fixed the local count is 355. In that case the kernel vectors need not stay fixed, but their independently checked pivots remain independent nearby by continuity and the kept minors remain strictly positive. There is no analogous assertion here of a single affine section of dimension 355.

For the four-site section, a host's contribution to any one normalized Gram block has nonnegative entries of total at most one. A perturbation of the law by $\delta p$ changes each block in operator norm by at most $\|\delta p\|_1$. All null vectors remain forced and the shifted test above therefore proves preservation of the 48 inequalities throughout the relative open ball of radius $2^{-60}$. Positivity of the law persists by the minimum-mass check.

There is an alternative check of the conversion factor in connected coordinates. Differentiate the inclusion-exclusion inverse with respect to the moment of a connected pattern $C$ of order $n\ge5$ with $e$ edges. A contributing supergraph must have exactly this large component and no edges between it and its complement. For each placement, the inverse on those $n$ labels is the signed sum of the $2^e$ subgraphs of $C$. On the remaining at most three labels it is the unchanged marginal probability distribution. Thus the sum of absolute coefficients of this column is at most

$$
\frac{8!\,2^e}{(8-n)!\,|\operatorname{Aut}C|}.
$$

Summing into unlabelled coordinates cannot increase this norm. Direct counts give maxima $107520,645120,10321920,82575360$ for $n=5,6,7,8$. At $n=8$ every placement contributing to a fixed subgraph has the same sign, determined by the difference in edge counts. The last maximum is attained even after grouping. Hence $\|\delta t\|_1<2^{-60}/82575360$ suffices. These radii are explicitly relative to the indicated section and coordinates.

## Negative separation and the role of repetition

I tested the table of 218 values of $F$ and 91 values of $H$ on all 388 labelled triangle-free graphs of order five. There are 57 orbits for the separate permutations of the triple and the pair in $F$. With the first site fixed there are 35 distinct centring equations on $H$, with disjoint nonempty supports. They all vanish. Interchanging the ordered arguments of $H$ makes the centring test fail on 375 of the 388 words. Thus orientation cannot be suppressed. One may extend both functions by zero on patterns with triangles. All the permutation identities then persist on those patterns.

For independent draws, including coincident vertex images, centre $h(x,Y)$ by averaging over the four possible second sites in $H$. This is centring for every fixed $x$. Consequently the cyclic products of two consecutive directed $h$ terms vanish by conditioning on the middle draw. The same need not hold for two edges both directed into that draw. The surviving expression is

$$
\mathbb E f^2+3\mathbb E h^2-6\mathbb E(fh)
=\mathbb E(f(X,Y,Z)-h(X,Y)-h(Y,Z)-h(Z,X))^2.
$$

Before using the cancellations the two $h$ terms at adjacent pairs would require nine positions. To reconstruct the three surviving coefficients for each host I used all orders $abcdefgh$, summing

$$
F(abc;de)F(abc;fg)+3H(ab;cde)H(ab;fgh)-6H(ab;cde)F(abf;gh).
$$

Swapping the two private triples in the last summand yields the convention of the Lean definition. The sum over all permutations is exactly $12\,\mathrm{cost}_i$ for all 410 hosts. Thus the true expectation is $\langle x,\mathrm{cost}\rangle/(3360N)$. Its normalization by the maximum absolute individual coefficient lies strictly between $-23/10^8$ and $-22/10^8$. In particular the separating sign persists on the whole open ball above. This argument uses neither the independence identities of the candidate law nor any sparse-half price.

The separating statistic is linear in the eight-site law. Sampling a physical graph with replacement gives a nonnegative value, even with zero weights. Integration over an arbitrary mixture preserves the inequality without any dissociation assumption on the mixture. One can also test any infinite exchangeable extension by restricting it to $n$ positions and drawing eight times from the uniform empirical graph. The probability of a collision is at most $28/n$. Conditional on distinct indices the random induced graph has the original eight-site marginal by exchangeability. The bounded statistic therefore has a nonnegative limit. The strict negative value rules out such an extension. None of these conclusions asserts that the finite law extends even one more position.

## Formal scope

The source `Helpers/Eight.lean` inspected here has SHA-256 `1dd6e36d5744b4fc0ff0df583dc8e37f11a743785e40ad0a9dc92d74375ad8e4`. The Lean formula uses eight independent draws, ignores the last draw in the first product, and assumes pointwise rotation of $F$ in three slots and pointwise four-term centring of $H$. The auxiliary kernel in `draws` is only a way to reuse finite averaging. It imposes no extra graph condition on the functions. The receipt contains

```text
'L128.Helpers.tr_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Helpers.eight_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Helpers.eight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the general finite identities and inequality. The verification of the concrete law, centring, Gram spectra, dimension, negative sign and radii in this report is mathematical and by integer computation in Python. It does not assert a Lean proof of the whole certificate. I checked the separate article reader of SHA-256 `7a75093250d0ce5f8fc90249e024944be814c973da07e119e729b1e011061bdd` against these formulas. Its enumeration by root isomorphisms accounts for both private factorials, its Schur subtraction allows negative off-diagonal entries, and its unlabelled disjoint tables suffice because both sets of labels can be permuted independently. The independent computation here checks the labelled tables directly.

