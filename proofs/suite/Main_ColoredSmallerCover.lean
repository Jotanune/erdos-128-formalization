import Main_ColoredSmallerMasks
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode

structure SmallAtlas (n:Nat) where
  forward:Vec
  backward:Vec
  graphs:Vec
  small:Vec
  owner:Vec
  marks:Vec
  ordinaryWitness:Vec
  markedWitness:Vec

def smallDigit {n:Nat} (hn:0<n) (bits:Nat) (i:Fin n):Fin n:=⟨((bits >>> (3*i.val))%8)%n,Nat.mod_lt _ hn⟩
def SmallAtlas.fwd {n:Nat} (s:SmallAtlas n) (hn:0<n) (p:Nat):Fin n→Fin n:=smallDigit hn (atN s.forward p)
def SmallAtlas.rev {n:Nat} (s:SmallAtlas n) (hn:0<n) (p:Nat):Fin n→Fin n:=smallDigit hn (atN s.backward p)
def SmallAtlas.perms {n:Nat} (s:SmallAtlas n) (hn:0<n):Bool:=bounded n.factorial (fun p=> decide
 (∀ i:Fin n,s.fwd hn p (s.rev hn p i)=i ∧ s.rev hn p (s.fwd hn p i)=i))
def SmallAtlas.equiv {n:Nat} (s:SmallAtlas n) (hn:0<n) (ok:s.perms hn=true) (p:Nat) (hp:p<n.factorial):Equiv.Perm (Fin n):=
  let inverse:=of_decide_eq_true (((bounded_iff _ _).mp ok) p hp)
  ⟨s.fwd hn p,s.rev hn p,fun i=>(inverse i).2,fun i=>(inverse i).1⟩

def smallTF (n g:Nat):Prop:=∀ i j k:Fin n,smallEdges g i j=true→smallEdges g j k=true→smallEdges g k i=false
instance (n g:Nat):Decidable (smallTF n g):=by unfold smallTF;infer_instance
def subsetLarge (n x m:Nat):Prop:=∀ i:Fin n,m.testBit i=true→x.testBit i=false
instance (n x m:Nat):Decidable (subsetLarge n x m):=by unfold subsetLarge;infer_instance

def coreLegal (n g m:Nat):Prop:=if n=5 ∧ m=31 then
  ∀ i j k l v:Fin n,(smallEdges g i j && smallEdges g j k && smallEdges g k l && smallEdges g l v &&
    smallEdges g v i && m.testBit i && m.testBit j && m.testBit k && m.testBit l && m.testBit v)=false
  else True
instance (n g m:Nat):Decidable (coreLegal n g m):=by unfold coreLegal;split <;> infer_instance

theorem core_pass {n g m:Nat} (h:n=5→noMarkedPentagon (smallModel n g 0 m)):coreLegal n g m:=by
  unfold coreLegal
  split
  next ok=>
    intro i j k l v
    by_contra bad
    have pos:=Bool.eq_true_of_not_eq_false bad
    simp only [Bool.and_eq_true] at pos
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ij,jk⟩,kl⟩,lv⟩,vi⟩,a⟩,b⟩,c⟩,d⟩,e⟩:=pos
    exact h ok.1 i j k l v ij jk kl lv vi ⟨a,b,c,d,e⟩
  next=>trivial

def SmallAtlas.ordinary {n:Nat} (s:SmallAtlas n) (hn:0<n):Bool:=
  bounded (2^(bitsCount n)) (fun g=>if smallTF n g then bounded (2^n) (fun x=>
    let q:=atN s.ordinaryWitness (2^n*g+x)
    let r:=q/n.factorial
    let f:=s.fwd hn (q%n.factorial)
    r<s.graphs.size && decide (∀ i:Fin n,x.testBit i=(atN s.small r).testBit (f i)) &&
      decide (∀ i j:Fin n,smallEdges g i j=smallEdges (atN s.graphs r) (f i) (f j))) else true)

def SmallAtlas.marked {n:Nat} (s:SmallAtlas n) (hn:0<n):Bool:=
  bounded s.graphs.size (fun r=>bounded (2^n) (fun m=>
    let g:=atN s.graphs r
    let x:=atN s.small r
    if subsetLarge n x m ∧ coreLegal n g m then
      let q:=atN s.markedWitness (2^n*r+m)
      let t:=q/n.factorial
      let f:=s.fwd hn (q%n.factorial)
      t<s.owner.size && atN s.owner t==r && decide (∀ i:Fin n,x.testBit i=x.testBit (f i)) &&
        decide (∀ i j:Fin n,smallEdges g i j=smallEdges g (f i) (f j)) &&
        decide (∀ i:Fin n,m.testBit i=(atN s.marks t).testBit (f i))
    else true))

def SmallAtlas.rep {n:Nat} (s:SmallAtlas n) (t:Nat):AuxMask n:=
  smallModel n (atN s.graphs (atN s.owner t)) (atN s.small (atN s.owner t)) (atN s.marks t)

theorem SmallAtlas.covers {n:Nat} (s:SmallAtlas n) (hn:0<n) (size:n=4∨n=5)
    (perms:s.perms hn=true) (ordinary:s.ordinary hn=true) (marked:s.marked hn=true)
    (a:AuxMask n) (legal:legalAux a) (core:n=5→noMarkedPentagon a):
    ∃ t:Fin s.owner.size,∃ p:Equiv.Perm (Fin n),a=auxPull (s.rep t) p:=by
  let g:=smallGraph a.1
  let x:=encode n a.1.1
  have eg i j:smallEdges g i j=a.1.2 i j:=small_graph_at size _ legal.1 legal.2.1 i j
  have ex (i:Fin n):x.testBit i=a.1.1 i:=encode_at _ _ _
  have admissible:smallTF n g:=by intro i j k;simpa only [eg] using legal.2.2.1 i j k
  have physical:=((bounded_iff _ _).mp ordinary) g (small_graph_bound size _)
  simp only [admissible,if_true] at physical
  have line:=((bounded_iff _ _).mp physical) x (encode_lt n _)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at line
  let code:=atN s.ordinaryWitness (2^n*g+x)
  let r:=code/n.factorial
  let p:=s.equiv hn perms (code%n.factorial) (Nat.mod_lt _ (Nat.factorial_pos _))
  have hr:r<s.graphs.size:=line.1.1
  have col (i:Fin n):a.1.1 i=(atN s.small r).testBit (p i):=(ex i).symm.trans (line.1.2 i)
  have graph (i j:Fin n):a.1.2 i j=smallEdges (atN s.graphs r) (p i) (p j):=(eg i j).symm.trans (line.2 i j)
  let m:=encode n (fun i=>a.2 (p.symm i))
  have cm (i:Fin n):m.testBit (p i)=a.2 i:=by simpa only [m,Equiv.symm_apply_apply] using encode_at n (fun i=>a.2 (p.symm i)) (p i)
  have large:subsetLarge n (atN s.small r) m:=by
    intro i;obtain ⟨j,rfl⟩:=p.surjective i
    simpa only [cm,←col] using legal.2.2.2 j
  have five:coreLegal n (atN s.graphs r) m:=by
    apply core_pass
    intro hn i j k l v
    obtain ⟨i,rfl⟩:=p.surjective i
    obtain ⟨j,rfl⟩:=p.surjective j
    obtain ⟨k,rfl⟩:=p.surjective k
    obtain ⟨l,rfl⟩:=p.surjective l
    obtain ⟨v,rfl⟩:=p.surjective v
    simpa only [smallModel,Function.comp_apply,←graph,cm] using core hn i j k l v
  have row:=((bounded_iff _ _).mp (((bounded_iff _ _).mp marked) r hr)) m (encode_lt n _)
  simp only [large,five,and_self,if_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at row
  let raw:=atN s.markedWitness (2^n*r+m)
  let t:Fin s.owner.size:=⟨raw/n.factorial,row.1.1.1.1⟩
  let perm:=s.equiv hn perms (raw%n.factorial) (Nat.mod_lt _ (Nat.factorial_pos _))
  have parent:atN s.owner t=r:=row.1.1.1.2
  refine ⟨t,p.trans perm,?_⟩
  apply Prod.ext
  · apply Prod.ext
    · funext i
      change a.1.1 i=(atN s.small (atN s.owner t)).testBit (perm (p i))
      rw [parent,col];exact row.1.1.2 (p i)
    · funext i j
      change a.1.2 i j=smallEdges (atN s.graphs (atN s.owner t)) (perm (p i)) (perm (p j))
      rw [parent,graph];exact row.1.2 (p i) (p j)
  · funext i
    change a.2 i=(atN s.marks t).testBit (perm (p i))
    rw [←cm];exact row.2 (p i)

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.core_pass
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.SmallAtlas.covers
