# Two complementary halves and a cyclic square

Internal statement audit. The accompanying HELPERS_LEAN.json binds
the four source modules, their eight printed declarations and all
49 local build dependencies. Reproduce the receipt check after
rebuilding Helpers.TwoHalves and Helpers.Eight.

~~~sh
python -I -S -B verify_bridges.py --formal FORMAL Helpers.Complement Helpers.TwoHalves Helpers.Cyclic Helpers.Eight
~~~

## Complementary withdrawals

The graph in complementary is finite and simple. Triangle-freeness
is unnecessary here. On a real probability weight w let X,Y be
nonnegative subweights summing to w, with mass(X)=(1+d)/2 and d≥0.
Every physical half must cost at least b. Let F be a finite random
subweight of X of mass d/2 whose componentwise mean is dX/(1+d).
In the notation of the statement, x=2E(X), y=2E(Y), ρ=2E(w)
and K=(1+d)E[2E(F)], with the outer E denoting expectation.
Expanding the two physical halves X−F and Y+F gives

\[
 2b(1+d)\le (1-d)x+K,\qquad
 2b(1+d)\le y+d(\rho-x)+K .
\]

No condition of disjoint support is needed. In two_halves the
subweight X splits into two nonnegative independent subweights.
The stronger assumption β≥b>0 forces each mass a to lie strictly
between d/2 and 1/2. Consequently d<1. Choosing the component
with probability 2a/(1+d) and scaling it by d/(2a) gives K=0.
The formula also covers d=0. The comparison of the mixed terms
then yields the two-sided bound in the literal output below.

## Cyclic cancellation

For independent draws with replacement from a finite probability
distribution, f needs only cyclic invariance. The directed h must
be centred in its second coordinate, at each first coordinate.
This makes the expectation of h(X,Y)h(Y,Z) vanish after averaging
over Z. Two rotations give the other cancellations. Taking the two
fresh positions of F and three of H independently supplies the
correct mixed product even if some sampled values coincide.
The centring hypothesis on the four slots following the first
slot of H must hold pointwise, including at ties.

The product formula in the eight-position statement uses
\[
 F(x,y,z,u,v)F(x,y,z,r,s)
 +3H(x,y,z,u,v)H(x,y,r,s,t)
 -6F(x,y,z,u,v)H(x,y,r,s,t).
\]
Its first term ignores the eighth argument. The finite expectation
is the square in the statement of eight_square after averaging over
three roots. Although some intermediate identities use the kernel
record for expectations, the terminal result eight takes an arbitrary
finite probability weight.

The separate paper on exchangeable laws proves the extension
obstruction using an exact rational distribution, matrix checks,
a passage to infinite laws and a coordinate argument. Only the finite
sampling identity and inequality of its cyclic lemma are part of the
above formal chain. The article’s graph distribution is a witness
against sufficiency of the specified tests. It yields no new value
of β for a physical graph.

## Separate internal validation of the example

I matched the hashes of both bilingual article packages, their
ancillary data and the two earlier internal review manifests. Those
reviews cover the obstruction and the dimensions. They are separate
from the Lean checks. Their records have the following digests.

| Record | SHA-256 |
|---|---|
| eight/eight.json | 0f21e693306334b6a148f55d0ae47aa5793370cd58bb929fca6d3744835f9066 |
| eight/eight.py | bc4a9a83b5d492ab016518c7e51dc1c3f3c27bce01bdefd4e82f4af33cb3463b |
| eight/REVIEW.md | d50fa5d76802ed2ec675d1c531aa648fa5152acb92fe5a8d7687553cac737608 |
| eight/verified.json | aae773285e2f4809d69f15f787c73b8337e9b932f6e2acb08ea7dfc477d28502 |
| eight-paper/eight.log | f90645da0ec82865001f670efef388d873c8f4e95096fba7ae6243c26c2214c1 |
| eight-paper/norm.log | 8b10242de0c56ba84e7aa02017373b57b0db86670e6cb2e231defb9aa414e443 |
| eight-paper/paper.json | 3caf3b77bb20b61c830976151f425f8bd406fe261decd06c15ba067739e215bd |
| eight-paper/REVIEW.md | efd92d99d5045adec668f39991e90f0a239053fda3e82a57a09a001a6e632d81 |

## Statements and printed axioms


~~~text
L128.Helpers.complementary.{u_1, u_2} {V : Type u_1} {Ω : Type u_2} [Fintype V] [Fintype Ω] {G : SimpleGraph V}
  {w X Y : V → ℝ} {μ : Ω → ℝ} {F : Ω → V → ℝ} {b d : ℝ} (ce : Erdos128.NoCheapHalf G w b) (hw : Erdos128.Normalized w)
  (hy : ∀ (i : V), 0 ≤ Y i) (hp : ∀ (i : V), X i + Y i = w i) (hm : ∑ i, X i = (1 + d) / 2) (hd : 0 ≤ d)
  (hμ : Erdos128.Normalized μ) (hc : ∀ (t : Ω), L128.Universal.Subweight X (F t)) (hf : ∀ (t : Ω), ∑ i, F t i = d / 2)
  (me : ∀ (i : V), (Erdos128.lawMean μ fun t => F t i) = d / (1 + d) * X i) :
  let x := 2 * Erdos128.energy G X;
  let y := 2 * Erdos128.energy G Y;
  let ρ := 2 * Erdos128.energy G w;
  let K := (1 + d) * Erdos128.lawMean μ fun t => 2 * Erdos128.energy G (F t);
  2 * b * (1 + d) ≤ (1 - d) * x + K ∧ 2 * b * (1 + d) ≤ y + d * (ρ - x) + K
'L128.Helpers.complementary' depends on axioms: [propext, Classical.choice, Quot.sound]

L128.Helpers.two_halves.{u_1} {V : Type u_1} [Fintype V] {G : SimpleGraph V} {w X Y : V → ℝ} {A : Bool → V → ℝ}
  {b d : ℝ} (hw : Erdos128.Normalized w) (hb : 0 < b) (hi : b ≤ L128.Bound23.beta G w) (hy : ∀ (i : V), 0 ≤ Y i)
  (hp : ∀ (i : V), X i + Y i = w i) (ha : ∀ (j : Bool) (i : V), 0 ≤ A j i) (ha' : ∀ (i : V), A true i + A false i = X i)
  (hz : ∀ (j : Bool), Erdos128.energy G (A j) = 0) (hm : ∑ i, X i = (1 + d) / 2) (hd : 0 ≤ d) :
  let x := 2 * Erdos128.energy G X;
  let y := 2 * Erdos128.energy G Y;
  let ρ := 2 * Erdos128.energy G w;
  d < 1 ∧
    2 * b * (1 + d) / (1 - d) ≤ x ∧
      4 * b * d ^ 2 / (1 - d) ≤ d * (x - 2 * b) ∧ d * (x - 2 * b) ≤ y - 2 * b + (ρ - 4 * b) * d
'L128.Helpers.two_halves' depends on axioms: [propext, Classical.choice, Quot.sound]

L128.Helpers.square.{u_1} {V : Type u_1} [Fintype V] (K : L128.Paths.Kernel V) {f : V → V → V → ℝ} {h : V → V → ℝ}
  (hrot : ∀ (i j k : V), f i j k = f j k i) (hzero : ∀ (i : V), K.av (h i) = 0) :
  (K.tr fun i j k => (f i j k - h i j - h j k - h k i) ^ 2) =
    ((K.tr fun i j k => f i j k ^ 2) + 3 * K.pair fun i j => h i j ^ 2) - 6 * K.tr fun i j k => f i j k * h i j
'L128.Helpers.square' depends on axioms: [propext, Classical.choice, Quot.sound]
L128.Helpers.centered.{u_1} {V : Type u_1} [Fintype V] {f : V → V → V → ℝ} {h : V → V → ℝ} (w : V → ℝ)
  (hw : ∀ (i : V), 0 ≤ w i) (hs : ∑ i, w i = 1) (hrot : ∀ (i j k : V), f i j k = f j k i)
  (hzero : ∀ (i : V), ∑ j, w j * h i j = 0) :
  0 ≤
    ∑ i, w i * ∑ j, w j * ∑ k, w k * f i j k ^ 2 + 3 * ∑ i, w i * ∑ j, w j * h i j ^ 2 -
      6 * ∑ i, w i * ∑ j, w j * ∑ k, w k * (f i j k * h i j)
'L128.Helpers.centered' depends on axioms: [propext, Classical.choice, Quot.sound]
L128.Helpers.center_from_four.{u_1} {V : Type u_1} [Fintype V] (K : L128.Paths.Kernel V) (H : V → V → V → V → ℝ)
  (hm : ∀ (a b c d : V), H a b c d + H b a c d + H c a b d + H d a b c = 0) : (K.av fun a => K.tr (H a)) = 0
'L128.Helpers.center_from_four' depends on axioms: [propext, Classical.choice, Quot.sound]

L128.Helpers.tr_product.{u_1} {V : Type u_1} [Fintype V] (K : L128.Paths.Kernel V) (F H : L128.Helpers.Five V) :
  L128.Helpers.avg8 K (L128.Helpers.joint F H) =
    ((K.tr fun x y z => K.pair (F x y z) ^ 2) + 3 * K.pair fun x y => K.tr (H x y) ^ 2) -
      6 * K.tr fun x y z => K.pair (F x y z) * K.tr (H x y)
'L128.Helpers.tr_product' depends on axioms: [propext, Classical.choice, Quot.sound]
L128.Helpers.eight_square.{u_1} {V : Type u_1} [Fintype V] (K : L128.Paths.Kernel V) (F H : L128.Helpers.Five V)
  (rot : ∀ (x y z u v : V), F x y z u v = F y z x u v)
  (zero : ∀ (x a b c d : V), H x a b c d + H x b a c d + H x c a b d + H x d a b c = 0) :
  L128.Helpers.avg8 K (L128.Helpers.joint F H) =
    K.tr fun x y z => (K.pair (F x y z) - K.tr (H x y) - K.tr (H y z) - K.tr (H z x)) ^ 2
'L128.Helpers.eight_square' depends on axioms: [propext, Classical.choice, Quot.sound]
L128.Helpers.eight.{u_1} {V : Type u_1} [Fintype V] (w : V → ℝ) (hw : ∀ (i : V), 0 ≤ w i) (hs : ∑ i, w i = 1)
  (F H : L128.Helpers.Five V) (rot : ∀ (x y z u v : V), F x y z u v = F y z x u v)
  (zero : ∀ (x a b c d : V), H x a b c d + H x b a c d + H x c a b d + H x d a b c = 0) :
  0 ≤ L128.Helpers.avg8 (L128.Helpers.draws w hw hs) (L128.Helpers.joint F H)
'L128.Helpers.eight' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~
