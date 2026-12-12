# Formal scope of the low-density theorem

The principal result applies to every finite symmetric real intensity
matrix A with entries in [0,1] and triangle-free positive support, and
every nonnegative real probability weight w. The statement written
with implications on nonzero entries forces a zero diagonal by taking
all three indices equal. Repetitions and zero coordinates are allowed.
Here ρ=wᵀAw whereas the energy of an occupation f is fᵀAf/2.
No extremal assumption is made on the original weight.

| Manuscript locator | Formal result | Scope |
|---|---|---|
| lem:short | L128.Tariff.initial | Initial excess interval, including the boundary. |
| lem:cubic | L128.Tariff.extended | Strict continuation in the long interval. |
| lem:both, eq:quota | L128.Tariff.profile, L128.Tariff.Shores.quota_bound | Both lower bounds use the original intensity cross cost. The quota input follows from the proved fixed-mass selection rule on a simple support. |
| prop:price | L128.Tariff.transfer, L128.Tariff.sufficient, L128.Tariff.rates_valid | The sufficient tests are proved for both signs and applied to every one of the 334 prices. |
| prop:adaptive | L128.Density.adaptive, L128.Density.Policy.castFour | Independent pairs of fresh positions. The quadratic majorant holds in conditional mean and the zero case of the localiser is included. |
| sec:certificate | L128.Density.Kit.paid, L128.Density.Data.checked, L128.Density.Data.all_negative | From physical draws to tariffs, signed products, matrices and the 410 signed sums. |
| th:main | L128.Density.intensities | Any real b with β≥b≥1/50 implies ρ>(7751/800)b. |
| th:main on a simple support | L128.Density.original, L128.Density.simple | The bound in terms of minimum energy and the physical half witness under ρ≤7751/40000. |
| cor:finite | L128.Density.ordinary | Order n>0. The premise is 80000 e(G)≤7751n² and the selected set has exactly ⌊n/2⌋ vertices. |
| prop:test | Separate exact rational argument | The exchangeable-law example, its sixteen pivots and signed ratio are checked by the article reader. They are outside the formal theorem. |

## Physical link and signs

Conditional on sampled vertices each unordered pair of positions receives
its own seed. An exchange of a fresh coordinate proves the required
independence from all mask functions. In particular two draws of the
same vertex give the diagonal intensity zero. No conditional probability
with a possibly vanishing denominator is taken. In the adaptive rule the
positive part multiplying a product of displacement coordinates is
nonnegative in expectation, because the two independent means are equal.
Applying that sign pointwise would be unjustified.

At each ordered draw the four or six initial positions specify the
applicable rules. Each cache entry is verified against the integer policy
formula. A read also checks that the masks and edge bit agree with its
declared address. A missing read rejects the entire sum. The two
orientations of the mixed term, both directions in the product and every
matrix entry are accounted for. The coefficient check has 66,979 cached
cells, 8,352,148 policy evaluations, 98,068 matrix entries and 9,547,462
signed scalar products. The host checks include all 16,531,200 relabellings.
The covering argument is a formal statement for every admissible sample.
A single cached value, a matrix factorization alone or the existence of
a compiled reader would establish none of these links by itself.

For each density guard the row denominator is restored by multiplying
the unordered maximum by twice the order of the automorphism group of
its six-position root. This restores all labelled root placements and
both orders of the free pair. In the other rows the literal ordered
histogram directly fixes the denominator. The row multipliers are
nonnegative, the denominators positive, and each signed quotient is
rounded upwards. Gram entries require no rounding in this convention.

The paper's two aggregate grids and the per-labelling calculation agree
on the maximizing host, the five-leaf star plus two isolated vertices.
The zero-based index 402 in both catalogues was cross-checked under
explicit canonical relabellings. The following maxima are properties of
the independent arithmetic records. Lean proves every required strict
sign without assuming a value or location for the maximum.

| Unit | Maximum integer |
|---|---:|
| 10⁻¹⁸ | −419607095236 |
| 10⁻³⁰ | −419607095666135867247439 |
| 1/(8! · 10²⁰) | −1691855809724515200 |

## Reproduction and basis of trust

From the article ancillary directory, use Python 3.11 or later with
assertions enabled.

~~~sh
python -I -S -B check_density.py
python -I -S -B check_ordered.py
~~~

The second output, with LF line endings and a final newline, has SHA-256
a72d7c33f2ab8c076b98f77029e7d859a025d5e6ad321575c64013df60b16a9f. The comparison with the 93 bin files can also be rerun
against the formal distribution by supplying a path to the same ancillary
directory. The script runs in read-only mode by default.

~~~sh
python -I -S -B emit_density.py --anc PATH_TO_ANC
~~~

The output DENSITY_DATA.json has SHA-256 5e52270da74eb31660c7b5649c1cce47c6ddb39a5a715c0851ddb5d559bb8d29.
The script compared all 410 entries in each of the three integer grids,
including the 410 signed costs reconstructed from the compact input.
Its catalogue correspondence is the identity permutation.

Replay Density.Main from source with the distribution build. The
verification record can then be reproduced with the following command.

~~~sh
python -I -S -B verify_bridges.py --formal PATH_TO_FORMAL Density.Main Tariff.Main
~~~

DENSITY_LEAN.json lists the complete local dependency keys and the
source, data and axiom records for both named families. The audit
covered 441 local modules, including 81 in Density and 57
in Tariff. The root dependency key of Density.Main is
d2f3c13a46cdb5489c87f7cb46419928913c374692a72694d9c964a03815d08f.

Direct compiled evaluation in Density is confined to 48 finite checks,
one combined matrix test, eleven checks of the policy tables and 36
batches of signed host sums. Kernel-only timing trials exceeded thirty
seconds in these three families. This adds Lean.ofReduceBool to the
trusted basis of the final result. There is no direct compiled
evaluation in Tariff. Its fixed-mass input already uses finite compiled
checks, as does the imported bijection of the permutation codes. The
receipt separates modules containing such a check from the theorem-level
axiom lists. No external graph inequality is assumed by the top-level
statements. This is a local audit and is separate from specialist peer
review.

## Terminal statements and transitive axiom lists

~~~text
L128.Density.weighted.{u} {V : Type u} [Fintype V] {G : SimpleGraph V} {A : V → V → ℝ} {w : V → ℝ}
  (h : L128.Colours.Scene G w A) {b : ℝ} (hb : 1 / 50 ≤ b) (high : b ≤ L128.Colours.beta A w) :
  7751 / 800 * b < L128.Colours.rho A w
L128.Density.intensities.{u} {V : Type u} [Fintype V] {A : V → V → ℝ} {w : V → ℝ} (hw : Erdos128.Normalized w)
  (hs : ∀ (i j : V), A i j = A j i) (lo : ∀ (i j : V), 0 ≤ A i j) (hi : ∀ (i j : V), A i j ≤ 1)
  (tf : ∀ (i j k : V), A i j ≠ 0 → A j k ≠ 0 → A k i = 0) {b : ℝ} (hb : 1 / 50 ≤ b) (high : b ≤ L128.Colours.beta A w) :
  7751 / 800 * b < L128.Colours.rho A w
L128.Density.physical.{u} {V : Type u} [Fintype V] {G : SimpleGraph V} {A : V → V → ℝ} {w : V → ℝ}
  (h : L128.Colours.Scene G w A) (hr : L128.Colours.rho A w ≤ 7751 / 40000) :
  ∃ f, Erdos128.PhysicalHalf w f ∧ L128.Colours.E A f < 1 / 50
L128.Density.simple.{u} {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (tf : Erdos128.TriangleFree G)
  (hw : Erdos128.Normalized w) (hr : 2 * Erdos128.energy G w ≤ 7751 / 40000) :
  ∃ f, Erdos128.PhysicalHalf w f ∧ Erdos128.energy G f < 1 / 50
L128.Density.original.{u} {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (tf : Erdos128.TriangleFree G)
  (hw : Erdos128.Normalized w) {b : ℝ} (hb : 1 / 50 ≤ b) (high : b ≤ L128.Bound23.beta G w) :
  7751 / 800 * b < 2 * Erdos128.energy G w
L128.Density.ordinary {W : Type} [Fintype W] {H : SimpleGraph W} (tf : Erdos128.TriangleFree H)
  (hn : 0 < Fintype.card W) (he : 80000 * H.edgeSet.ncard ≤ 7751 * Fintype.card W ^ 2) :
  ∃ D, D.card = Fintype.card W / 2 ∧ 50 * (SimpleGraph.induce (↑D) H).edgeSet.ncard < Fintype.card W ^ 2
'L128.Density.weighted' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Density.intensities' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Density.physical' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Density.simple' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Density.original' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Density.ordinary' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~
