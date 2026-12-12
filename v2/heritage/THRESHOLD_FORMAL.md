# The universal bound and the finite graph statement

The main theorem (`th:main`) corresponds to `L128.Bound23.beta_lt`. Its
expanded form `L128.Bound23.original` exposes all inputs, the exact mass and
the single count of an undirected edge. It allows coordinates of weight
zero. The integer corollary (`cor:integer`) uses `finite_strict` for a graph
of positive order. The order-zero statement uses `finite_weak`. Strictness
would be impossible on an empty vertex set.

The proof first pays each price on the support of the corresponding program
and applies the signed sum on its active domain. The common quota input
is discharged by `L128.Balance.partitions`. The union of the programs
gives an actual half. The minimum formulation then follows by the equivalence
with strict feasibility. The integer step supplies a vertex set in the
original graph and counts edges through its induced edge set. No oracle
for row signs, price validity or an interval cover remains in these signatures.

The archived build has dependency key
`13bbc8e60367ba24f99987d9988010c26972a6f342967ce50eed41ecb4573fb6`.
The internal receipt check covered 2,877 local modules. It revisited their
source, input and object hashes and their imports. Of these sources, 1,528
contain `native_decide`. This count records source occurrences by module.
The terminal dependency on `Lean.ofReduceBool` means that the proof
trusts compiled evaluation alongside the ordinary logical foundations.
A fresh compilation, a term audit and the review of the mathematical text
are separate tests.

Run the following command after the formal build and compare with
`THRESHOLD_FORMAL.json`.

```sh
python -I -S -B verify_bridges.py --formal path/to/formal Bound23.Final
```

## Literal output for the four signatures and seven axiom queries

```text
L128.Bound23.original.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
  (tf : ∀ (a b c : V), G.Adj a b → G.Adj b c → ¬G.Adj c a) (hn : ∀ (v : V), 0 ≤ w v) (hm : ∑ v, w v = 1) :
  ∃ f,
    (∀ (v : V), 0 ≤ f v ∧ f v ≤ w v) ∧ ∑ v, f v = 1 / 2 ∧ (∑ i, ∑ j, if G.Adj i j then f i * f j else 0) / 2 < 23 / 1000
L128.Bound23.beta_lt.{u} {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (tf : Erdos128.TriangleFree G)
  (hw : Erdos128.Normalized w) : L128.Bound23.beta G w < 23 / 1000
L128.Bound23.finite_strict {W : Type} [Fintype W] (H : SimpleGraph W) (tf : Erdos128.TriangleFree H)
  (hn : 0 < Fintype.card W) :
  ∃ S, S.card = Fintype.card W / 2 ∧ 1000 * (SimpleGraph.induce (↑S) H).edgeSet.ncard < 23 * Fintype.card W ^ 2
L128.Bound23.finite_weak {W : Type} [Fintype W] (H : SimpleGraph W) (tf : Erdos128.TriangleFree H) :
  ∃ S, S.card = Fintype.card W / 2 ∧ 1000 * (SimpleGraph.induce (↑S) H).edgeSet.ncard ≤ 23 * Fintype.card W ^ 2
'L128.Bound23.paid' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.program_bound' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.weighted' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.beta_lt' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.original' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.finite_strict' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.finite_weak' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```
