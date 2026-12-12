# Mathematical and editorial review of fixed-mass selection

The texts reviewed are *Sparse selections of fixed mass with prescribed
marginals in triangle-free graphs* and *Selecciones dispersas de masa
fija con marginales prescritas en grafos sin triángulos*. The decision
is favorable for both editions, subject to the computational trust
statement below. This is an internal cross-check. The reviewer also
implemented the Gram calculation, so the review of that component is
a consistency check by its implementer. The review of the cut calculation,
the composition, the arithmetic and the exposition was independent of
their implementation.

## Mathematical scope

The weights may vanish. Their total mass \(M\) is strictly positive.
For every \(0\le h\le M\) the random subweight has mass exactly \(h\) in
each outcome, has expectation \(h w_v/M\) at each vertex and satisfies
\(\mathbb E E(F)\le 8h^3/(27M)\), each edge counted once. The definition
of $\mathrm{Model}$ in the formal proof includes a normalized finite
probability law, both coordinate bounds and all three assertions.
A uniform edge with \(M=1\) and \(h=3/4\) forces cost at least \(1/8\).
The two endpoint occupations with equal probability realize the mean.
The coefficient is sharp. The expected linear term follows directly from
the marginals, and one outcome attains at most the resulting expectation.
The cut statement uses that outcome for both of its inequalities.

In the normalization \(2M\mathbb E E(F)/h^3\) for \(h>0\), the public
[cut profiles of qper74](https://github.com/qper74/erdos-128-sparse-halves/blob/dc4c689fb9a9efa390d7d7d37356c3515521cbc4/problems/erdos-128/cut_profiles.md#L57-L88)
already discuss the obstruction \(16/27\) and give the upper bound
\(5/8\). The manuscript proves the matching upper bound and credits
this antecedent. No priority claim is needed for the single-edge example.

## Audit of the derivation

I checked separately the zero quota, normalization to unit quota,
removal of an independent part, thinning and complementation. The
large-selection cases and the thinned half cover through mass \(7/3\).
For \(7/3\le k\le11/4\) the switch at \(s_0=k/3-1/24\) assigns the
two sides to the third-part law and a maximizer of \(D_v+d_v/3\).
The overlap at equality is harmless. From \(11/4\) to \(3\) the third-part
estimate uses \(s\le1\). For the larger masses I checked the tilted
law, its normalization and marginals, and the variance calculation
including the sign of the coefficient of the centered moment.

The independent checker multiplies polynomials in the power basis
before converting to Bernstein coefficients. All 199 coefficients
are positive, split into 16 for the low-degree cases, 16 for transitions,
8 for thirds, 144 for the middle regime and 15 for the biased law. The
middle minimum is \(1072051/50331648\). For the bisection argument
the two polynomial identities hold and the quartic has coefficients
\(551/100,4297/100,12473/300,769/20,119/4\) on \([1/10,1/2]\).
The separate cut report gives the seven-position activations, endpoint
at zero residual mass, orientation factors and independent check of
all 107 negative scores. The strict separation margin is unrelated to
strictness of the partition bound.

For rounding, the support of the fractional entries in the incidence
bipartite graph has no vertex of degree one. A simple cycle uses at most
three columns, and along its alternating variation each affected column
has two entries moving in opposite directions. Its only possible quadratic
term comes from their edge and is nonpositive. An endpoint therefore
does not increase the sum of column costs, preserves both margins and
removes at least one fractional entry. The written proof works for
integer column sums. The formal theorem uses the same integer sum for
all columns, precisely what the application requires. This distinction
is explicit in both editions.

## Correspondence with Lean

The closure of `Balance.Selection` contains 234 local modules, including
174 from the selection and partition developments. I recomputed the
import keys, source hashes, object hashes, data digests and recorded
axiom outputs. The root key is
`b222d73d321073896864add63001a1df463049f1d40bbc9942b983873bc7fb75`.
A concurrent change at the root was caught by the first digest check.
After the source and build receipt stabilized, a full fresh reading
of its dependencies succeeded.

The implication in `L128.Selection.selection` takes the two balanced
partition statements. `L128.Balance.partitions` proves them. The composed
statements have no external partition hypothesis. The three compiled
checks compare integer matrix products and the two batches of Gram
sums. They occur only in `Balance.Gram.Factored`,
`Balance.Gram.Batch1` and `Balance.Gram.Batch2`. The cut totals and
the separation use kernel verification. The results relying on
`Lean.ofReduceBool` also trust compiled evaluation.

~~~text
'L128.Selection.selection' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Selection.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.two' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.three' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Balance.round' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.partitions' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Balance.selection' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Balance.linear_selection' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Balance.cut_selection' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~

## Edition checks

The source hashes, references and supplements are listed in
`FIXED_MASS_PAPERS.json`. Both editions agree in 47 displayed
formulas, 36 labels, 27 distinct cross-references, six citation groups,
55 environment openings and author. Their three supplementary files
are byte-identical across languages. All 18 sets of integer square
factors in the paper agree with the column-major files read by Lean.
I ran both supplied arithmetic checkers as well as the independent
calculation.

~~~sh
python -I -S -B verify_fixed_mass.py
python -I -S -B verify_balance_cut.py --formal path/to/formal
python -I -S -B verify_fixed_mass_lean.py --formal path/to/formal Balance.Selection
~~~

The last check requires the objects and receipts produced by a local
replay. A run-specific object digest or elapsed time can differ across
machines. The command recomputes these against the local receipts.

