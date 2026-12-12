import Even.Sample

/-! Seven samples, with one, three or five common positions.
The two disjoint wings are independent conditional on the common tuple.
Their images in the sampled graph need not be distinct. -/
namespace L128.Balance.Gram
open Erdos128 Host Flags
open L128.Bound23.Even (kernelDot kernelDot_sum rootTag flagTag indicator)
open scoped Classical

structure MatrixBlock where
  dim : Nat
  key : Nat
  tags : Array Nat
  matrix : Array Int
  factors : Array Int

def MatrixBlock.atFlag (a : MatrixBlock) (x : Nat) : Nat := a.tags.getD x 0 % a.dim
def MatrixBlock.read (a : MatrixBlock) (i j : Nat) : Int := a.matrix.getD (i*a.dim+j) 0
def MatrixBlock.word (a : MatrixBlock) (x y : Nat) : Int := a.read (a.atFlag x) (a.atFlag y)

/-- Every signed entry, including every off-diagonal entry, is compared
with the dot product of the corresponding integer columns. -/
def MatrixBlock.valid (a : MatrixBlock) : Bool :=
  decide (0 < a.dim) && each a.dim fun i => each a.dim fun j =>
    a.read i j == kernelDot a.factors (i*a.dim) (j*a.dim) a.dim

theorem MatrixBlock.factored {a : MatrixBlock} (ha : a.valid = true) (x y : Nat) :
    a.word x y = kernelDot a.factors (a.atFlag x*a.dim) (a.atFlag y*a.dim) a.dim := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,each_iff,beq_iff_eq] at ha
  exact ha.2 _ (Nat.mod_lt _ ha.1) _ (Nat.mod_lt _ ha.1)

theorem MatrixBlock.positive {I : Type*} [Fintype I] {a : MatrixBlock}
    (ha : a.valid = true) (w : I → ℝ) (g : I → Nat) :
    0 ≤ ∑ i, w i * ∑ j, w j * (a.word (g i) (g j):ℝ) := by
  let value (i : I) (k : Nat) : ℝ := a.factors.getD (a.atFlag (g i)*a.dim+k) 0
  have H (i j : I) : (a.word (g i) (g j):ℝ) =
      ∑ k ∈ Finset.range a.dim, value i k * value j k := by
    rw [factored ha,kernelDot_sum]
  have J : (∑ i, w i * ∑ j, w j * (a.word (g i) (g j):ℝ)) =
      ∑ k ∈ Finset.range a.dim, (∑ i, w i * value i k)^2 := by
    simp only [H,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.range a.dim)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact J.symm ▸ (Finset.sum_nonneg fun k _ => sq_nonneg (∑ i, w i * value i k))

/-- One oriented pattern per root isomorphism class suffices. A root
pattern lacking a block has zero cost in every extension. -/
structure Booklet where
  indices : Array Nat
  matrices : Array MatrixBlock

def catalogue (n : Nat) (ks : List MatrixBlock) : Booklet :=
  ⟨(Array.range n).map (fun key => (ks.map MatrixBlock.key).idxOf key),ks.toArray⟩

def Booklet.find (d : Booklet) (key : Nat) : Option MatrixBlock :=
  d.matrices[d.indices.getD key d.matrices.size]?

def Booklet.Valid (d : Booklet) := ∀ a ∈ d.matrices, a.valid = true

def Booklet.word (d : Booklet) (key x y : Nat) : Int :=
  match d.find key with
  | none => 0
  | some a => a.word x y

theorem catalogue_valid {n : Nat} {ks : List MatrixBlock}
    (h : ∀ a ∈ ks, a.valid = true) : (catalogue n ks).Valid := by
  intro a ha
  exact h a (Array.mem_toArray.mp ha)

variable {α V : Type*} {r k : Nat} {d : Booklet}

theorem Booklet.Valid.positive {I : Type*} [Fintype I] (hd : d.Valid)
    (key : Nat) (w : I → ℝ) (g : I → Nat) :
    0 ≤ ∑ i, w i * ∑ j, w j * (d.word key (g i) (g j):ℝ) := by
  cases h : d.find key with
  | none => simp [Booklet.word,h]
  | some a =>
    simp only [Booklet.word,h]
    unfold Booklet.find at h
    exact MatrixBlock.positive (hd a (Array.mem_of_getElem? h)) w g

def observe (r k : Nat) (d : Booklet) (A : α → α → Bool) (x : Fin (r+(k+k)) → α) : Int :=
  d.word (rootTag A (first (k+k) x)) (flagTag A (first (k+k) x) (first k (last r x)))
    (flagTag A (first (k+k) x) (last k (last r x)))

theorem observation_map {A : α → α → Bool} {B : V → V → Bool}
    (x : Fin (r+(k+k)) → α) (y : Fin (r+(k+k)) → V)
    (he : ∀ i j, A (x i) (x j) = B (y i) (y j)) :
    observe r k d A x = observe r k d B y := by
  simp only [observe,first,last,flagTag,rootTag,he]

variable [Fintype V] {w : V → ℝ} {G : SimpleGraph V}

theorem Booklet.Valid.mean (hd : d.Valid) (hw : Normalized w)
    (r k : Nat) (G : SimpleGraph V) :
    0 ≤ lawMean (iid w (r+(k+k))) fun x =>
        (observe r k d (indicator G) x:ℝ) := by
  rw [split_mean]
  unfold lawMean
  apply Finset.sum_nonneg
  intro x _
  refine mul_nonneg ((normalized_iid hw _).1 _) ?_
  change 0 ≤ lawMean (iid w (k+k)) fun y =>
    (observe r k d (indicator G) (Fin.append x y):ℝ)
  rw [split_mean]
  simp only [observe,first_append,last_append]
  exact hd.positive (rootTag (indicator G) x) (iid w k) (flagTag (indicator G) x)

end L128.Balance.Gram
#print axioms L128.Balance.Gram.MatrixBlock.factored
#print axioms L128.Balance.Gram.observation_map
#print axioms L128.Balance.Gram.Booklet.Valid.mean
