import Projection.Trace5

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/-- Orientation can be discarded only for symmetric Gram entries. -/
theorem Grid.swapped (b : Grid) (i j : ℕ) : b.atPair i j=b.atPair j i := by
  by_cases he : i=j
  · rw [he]
  simp only [Grid.atPair]
  split_ifs <;> first | rfl | omega

theorem Blocks.swapped (k : Blocks) (i j : ℕ) : k.cost i j=k.cost j i := by
  unfold cost
  by_cases he:i/k.radix=j/k.radix
  · rw [if_pos he,if_pos he.symm,he,Grid.swapped]
  · rw [if_neg he,if_neg (Ne.symm he)]

def reversal (a b : Marker) :=
  (a.left==b.right) && (a.right==b.left) && (a.permLeft==b.permRight) &&
  (a.permRight==b.permLeft) && (a.left != a.right)

def primary (a : Marker) := decide (a.left<a.right)
def emptyMarker : Marker := ⟨0,0,0,0,0⟩
def twist (q : Array ℕ) (i : ℕ) := q[i]?.getD 0

def mirrors (xs : List Marker) (q : Array ℕ) :=
  let v:=xs.toArray
  each xs.length fun i=>
    let j:=twist q i
    decide (j<xs.length) && twist q j==i &&
    reversal (v[i]?.getD emptyMarker) (v[j]?.getD emptyMarker)

def Mirrored (xs : List Marker) : Prop :=
  ∃ σ : Equiv.Perm (Fin xs.length),∀ i,reversal (xs.get i) (xs.get (σ i))=true

theorem mirrored {xs : List Marker} {q : Array ℕ} (h : mirrors xs q=true) : Mirrored xs := by
  simp only [mirrors,each_iff,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  let f (i : Fin xs.length) : Fin xs.length:=⟨twist q i,(h i i.isLt).1.1⟩
  have inv : Function.Involutive f:=fun i=>Fin.ext (h i i.isLt).1.2
  refine ⟨⟨f,f,inv,inv⟩,?_⟩
  intro i
  have ht:=(h i i.isLt).2
  change reversal (xs.get i) (xs.get (f i))=true
  simpa only [List.getElem?_toArray,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (h i i.isLt).1.1,Option.getD_some] using ht

theorem split_primary (xs : List Marker) (f : Marker→ℤ) :
    ((xs.filter primary).map f).sum=(xs.map fun g=>if primary g then f g else 0).sum := by
  induction xs with
  | nil=>simp
  | cons g xs ih=>cases hg:primary g <;> simp [hg,ih]

theorem reversal_ok {a b : Marker} (h : reversal a b=true) (k : Blocks)
    (r m : ℕ) (T : Book) (t : Palette) (p : ℕ→ℕ) :
    let f := fun g=>k.cost (tie r m T t p g).1 (tie r m T t p g).2
    f a = (if primary a then f a else 0) + (if primary b then f b else 0) := by
  simp only [reversal,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩:=h
  have hi : b.left≠b.right := by omega
  by_cases hh : b.left<b.right
  · simp only [primary,ha,hb,decide_eq_true_eq,if_neg (not_lt_of_ge hh.le),if_pos hh,
      zero_add,tie,hc,hd]
    exact Blocks.swapped _ _ _
  · simp only [primary,ha,hb,decide_eq_true_eq,if_pos (show b.right<b.left from by omega),
      if_neg hh,add_zero]

theorem int_map_get {α : Type*} (F : α → ℤ) (ds : List α) :
    (ds.map F).sum = ∑ i : Fin ds.length, F (ds.get i) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,ih]
    exact (Fin.sum_univ_succ (n := ds.length) (fun i => F ((d::ds).get i))).symm

theorem half (k : Blocks) {xs : List Marker} (hx : Mirrored xs) (r m : ℕ)
    (T : Book) (t : Palette) (p : ℕ→ℕ) :
    subtotal k xs (tie r m T t p)=2*subtotal k (xs.filter primary) (tie r m T t p) := by
  obtain ⟨σ,hs⟩:=hx
  unfold subtotal
  rw [split_primary,int_map_get,int_map_get,two_mul]
  conv_rhs => rhs; rw [←Equiv.sum_comp σ]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>reversal_ok (hs i) k r m T t p

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Grid.swapped
#print axioms L128.Bound23.Price.Projection.Blocks.swapped
#print axioms L128.Bound23.Price.Projection.mirrored
#print axioms L128.Bound23.Price.Projection.split_primary
#print axioms L128.Bound23.Price.Projection.reversal_ok
#print axioms L128.Bound23.Price.Projection.int_map_get
#print axioms L128.Bound23.Price.Projection.half
