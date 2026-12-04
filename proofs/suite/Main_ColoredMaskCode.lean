import Main_ColoredIndependentCover
namespace SparseHalfSuite.ColoredCuts.MaskCode

def encode : (n:Nat)→(Fin n→Bool)→Nat
  | 0,_=>0
  | n+1,f=>Nat.bit (f 0) (encode n (fun i=>f i.succ))

theorem encode_lt : ∀ n (f:Fin n→Bool),encode n f<2^n:=by
  intro n
  induction n with
  | zero=>intro f;norm_num [encode]
  | succ n ih=>
    intro f
    have := ih (fun i=>f i.succ)
    simp only [encode,pow_succ]
    rw [Nat.bit_val]
    cases f 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem encode_at : ∀ n (f:Fin n→Bool) (i:Fin n),(encode n f).testBit i.val=f i:=by
  intro n
  induction n with
  | zero=>intro f i;exact i.elim0
  | succ n ih=>
    intro f i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [encode,Nat.testBit_bit_zero]
    · simpa only [encode,Fin.val_succ,Nat.testBit_bit_succ] using ih (fun j=>f j.succ) j

def pairAt : Fin 15→(Fin 6×Fin 6):= ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def index (i j:Fin 6):Fin 15:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  ⟨(a*(11-a)/2+(b-a-1))%15,Nat.mod_lt _ (by decide)⟩
def edges (g:Nat) (i j:Fin 6):Bool:=if i=j then false else g.testBit (index i j).val
def graphMask (e:Fin 6→Fin 6→Bool):Nat:=encode 15 (fun t=>e (pairAt t).1 (pairAt t).2)

theorem index_good : ∀ i j:Fin 6,i<j→pairAt (index i j)=(i,j):=by decide
theorem index_symm (i j:Fin 6):index j i=index i j:=by simp [index,min_comm,max_comm]
theorem graph_at (e:Fin 6→Fin 6→Bool) (ir:∀ i,e i i=false) (sy:∀ i j,e i j=e j i) (i j:Fin 6):
    edges (graphMask e) i j=e i j:=by
  unfold edges graphMask
  by_cases eq:i=j
  · subst j;simp [ir]
  · simp only [eq,if_false,encode_at]
    rcases lt_or_gt_of_ne eq with less|more
    · rw [index_good i j less]
    · rw [index_symm j i,index_good j i more];exact sy j i

def model (g x m:Nat):MarkedSix:=((x.testBit ∘ Fin.val,edges g),m.testBit ∘ Fin.val)

theorem represented (a:MarkedSix) (h:allowedIndependent a):
    let g:=graphMask a.1.2
    let x:=encode 6 a.1.1
    let m:=encode 6 a.2
    a=model g x m ∧ g<32768 ∧ x<64 ∧ m<64:=by
  dsimp only
  refine ⟨?_,encode_lt 15 _,encode_lt 6 _,encode_lt 6 _⟩
  apply Prod.ext
  · apply Prod.ext
    · funext i;exact (encode_at 6 _ i).symm
    · funext i j;exact (graph_at a.1.2 h.1.1 h.1.2.1 i j).symm
  · funext i;exact (encode_at 6 _ i).symm

end SparseHalfSuite.ColoredCuts.MaskCode
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.encode_lt
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.encode_at
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.index_symm
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.index_good
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.graph_at
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.represented
