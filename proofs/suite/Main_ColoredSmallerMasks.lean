import Main_ColoredFlagEncoder
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode

def bitListNat (l:List Bool):Nat:=l.foldr Nat.bit 0

theorem bitList_bound (l:List Bool):bitListNat l<2^l.length:=by
  induction l with
  | nil=>norm_num [bitListNat]
  | cons h t ih=>
    change Nat.bit h (bitListNat t)<2^(t.length+1)
    rw [Nat.bit_val,pow_succ]
    cases h <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem bitList_at (l:List Bool) (k:Nat) (bound:k<l.length):(bitListNat l).testBit k=l[k]:=by
  induction l generalizing k with
  | nil=>simp at bound
  | cons h t ih=>
    cases k with
    | zero=>exact Nat.testBit_bit_zero _ _
    | succ k=>
      change (Nat.bit h (bitListNat t)).testBit (k+1)=_
      rw [Nat.testBit_bit_succ];exact ih _ (by simpa using bound)

def bitsCount (n:Nat):Nat:=n*(n-1)/2
def smallIndex {n:Nat} (i j:Fin n):Nat:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  a*(2*n-a-1)/2+(b-a-1)
def smallEdges {n:Nat} (g:Nat) (i j:Fin n):Bool:=if i=j then false else g.testBit (smallIndex i j)
def smallGraph {n:Nat} (a:PlainType n):Nat:=bitListNat ((orderedPairs n).map (fun p=>a.2 p.1 p.2))

theorem small_indices (n:Nat) (hn:n=4 ∨ n=5):
    (orderedPairs n).length=bitsCount n ∧
    ∀ i j:Fin n,i<j→(orderedPairs n)[smallIndex i j]?=some (i,j):=by
  rcases hn with rfl|rfl <;> decide

theorem small_graph_bound {n:Nat} (hn:n=4 ∨ n=5) (a:PlainType n):smallGraph a<2^(bitsCount n):=by
  simpa only [List.length_map,(small_indices n hn).1] using bitList_bound ((orderedPairs n).map (fun p=>a.2 p.1 p.2))

theorem small_graph_at {n:Nat} (hn:n=4 ∨ n=5) (a:PlainType n) (ir:∀ i,a.2 i i=false)
    (sy:∀ i j,a.2 i j=a.2 j i) (i j:Fin n):smallEdges (smallGraph a) i j=a.2 i j:=by
  have above (u v:Fin n) (lt:u<v):
      (smallGraph a).testBit (smallIndex u v)=a.2 u v:=by
    obtain ⟨len,idx⟩:=small_indices n hn
    obtain ⟨size,val⟩:=List.getElem?_eq_some_iff.mp (idx u v lt)
    rw [smallGraph,bitList_at _ _ (by simpa using size),List.getElem_map,val]
  rcases lt_trichotomy i j with lo|eq|hi
  · simpa only [smallEdges,lo.ne,if_false] using above i j lo
  · subst j;simp [smallEdges,ir]
  · have eq:smallIndex i j=smallIndex j i:=by simp [smallIndex,min_comm,max_comm]
    simp only [smallEdges,hi.ne',if_false,eq,above j i hi,sy j i]

def smallModel (n g x m:Nat):AuxMask n:=((x.testBit ∘ Fin.val,smallEdges g),m.testBit ∘ Fin.val)

theorem small_model (n:Nat) (hn:n=4 ∨ n=5) (a:AuxMask n) (h:legalAux a):
    let g:=smallGraph a.1
    let x:=encode n a.1.1
    let m:=encode n a.2
    a=smallModel n g x m ∧ g<2^(bitsCount n) ∧ x<2^n ∧ m<2^n:=by
  dsimp only
  refine ⟨?_,small_graph_bound hn _,encode_lt n _,encode_lt n _⟩
  apply Prod.ext
  · apply Prod.ext
    · funext i;exact (encode_at n _ i).symm
    · funext i j;exact (small_graph_at hn a.1 h.1 h.2.1 i j).symm
  · funext i;exact (encode_at n _ i).symm
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.bitList_bound
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.bitList_at
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.small_indices
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.small_graph_bound
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.small_graph_at
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.small_model
