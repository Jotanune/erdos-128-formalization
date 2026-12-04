import Main_ColoredMaskCode
namespace SparseHalfSuite.ColoredCuts.MaskCode

def readArray (s:String):Array Nat:=((s.splitOn ",").toArray.mapM String.toNat?).getD #[]
abbrev Vec:=Array Nat
def atN (v:Vec) (i:Nat):Nat:=v[i]?.getD 0

structure Atlas where
  forward:Vec
  backward:Vec
  uncolored:Vec
  graphs:Vec
  small:Vec
  owners:Vec
  masks:Vec
  stageA:Vec
  stageB:Vec
  stageC:Vec

def digit (bits:Nat) (i:Fin 6):Fin 6:=⟨((bits >>> (3*i.val))%8)%6,Nat.mod_lt _ (by decide)⟩

def Atlas.mapF (a:Atlas) (p:Nat):Fin 6→Fin 6:=digit (atN a.forward p)
def Atlas.mapB (a:Atlas) (p:Nat):Fin 6→Fin 6:=digit (atN a.backward p)
def Atlas.dimension (a:Atlas):Bool:=a.forward.size==720 && a.backward.size==720 &&
  a.graphs.size==1031 && a.small.size==1031 && a.owners.size==5927 && a.masks.size==5927 &&
  a.stageA.size==32768 && a.stageB.size==64*a.uncolored.size && a.stageC.size==64*1031

def bounded (n:Nat) (p:Nat→Bool):Bool:=(List.range n).all p

theorem bounded_iff (n:Nat) (p:Nat→Bool):bounded n p=true ↔ ∀ i,i<n→p i=true:=by
  simp [bounded,List.all_eq_true]

def Atlas.permCheck (a:Atlas):Bool:=bounded 720 (fun p=>decide
    (∀ i:Fin 6,a.mapF p (a.mapB p i)=i ∧ a.mapB p (a.mapF p i)=i))

def Atlas.equiv (a:Atlas) (good:a.permCheck=true) (p:Nat) (hp:p<720):Equiv.Perm (Fin 6):=
  let valid:=of_decide_eq_true (((bounded_iff _ _).mp good) p hp)
  ⟨a.mapF p,a.mapB p,fun i=>(valid i).2,fun i=>(valid i).1⟩

def tf (g:Nat):Prop:=∀ i j k:Fin 6,edges g i j=true→edges g j k=true→edges g k i=false
instance (g:Nat):Decidable (tf g):=by unfold tf;infer_instance
def goodMark (g x m:Nat):Prop:=
  (∀ i:Fin 6,m.testBit i=true→x.testBit i=false) ∧
  (∀ i j:Fin 6,m.testBit i=true→m.testBit j=true→edges g i j=false)
instance (g x m:Nat):Decidable (goodMark g x m):=by unfold goodMark;infer_instance

/-- All four codes use the pullback convention: source at i equals target at p i. -/
def Atlas.firstCheck (a:Atlas):Bool:=bounded 32768 (fun g=>
  if tf g then
    let s:=atN a.stageA g
    let u:=s/720
    let f:=a.mapF (s%720)
    u<a.uncolored.size && decide (∀ i j:Fin 6,edges g i j=edges (atN a.uncolored u) (f i) (f j))
  else true)

def Atlas.secondCheck (a:Atlas):Bool:=bounded a.uncolored.size (fun u=>bounded 64 (fun x=>
  let s:=atN a.stageB (64*u+x)
  let r:=s/720
  let f:=a.mapF (s%720)
  r<1031 && decide (∀ i:Fin 6,x.testBit i=(atN a.small r).testBit (f i)) &&
    decide (∀ i j:Fin 6,edges (atN a.uncolored u) i j=edges (atN a.graphs r) (f i) (f j))))

def Atlas.thirdCheck (a:Atlas):Bool:=bounded 1031 (fun r=>bounded 64 (fun m=>
  let g:=atN a.graphs r
  let x:=atN a.small r
  if goodMark g x m then
    let s:=atN a.stageC (64*r+m)
    let t:=s/720
    let f:=a.mapF (s%720)
    t<5927 && atN a.owners t==r && decide (∀ i:Fin 6,x.testBit i=x.testBit (f i)) &&
      decide (∀ i j:Fin 6,edges g i j=edges g (f i) (f j)) &&
      decide (∀ i:Fin 6,m.testBit i=(atN a.masks t).testBit (f i))
  else true))

theorem Atlas.first (a:Atlas) (p:a.permCheck=true) (ok:a.firstCheck=true) (g:Nat) (hg:g<32768) (legal:tf g):
    ∃ u,u<a.uncolored.size ∧ ∃ e:Equiv.Perm (Fin 6),∀ i j,edges g i j=edges (atN a.uncolored u) (e i) (e j):=by
  have item:=((bounded_iff _ _).mp ok) g hg
  dsimp only at item
  simp only [legal,if_true,Bool.and_eq_true,decide_eq_true_eq] at item
  let s:=atN a.stageA g
  exact ⟨s/720,item.1,a.equiv p (s%720) (Nat.mod_lt _ (by decide)),item.2⟩

theorem Atlas.second (a:Atlas) (p:a.permCheck=true) (ok:a.secondCheck=true)
    (u x:Nat) (hu:u<a.uncolored.size) (hx:x<64):
    ∃ r,r<1031 ∧ ∃ e:Equiv.Perm (Fin 6),(∀ i:Fin 6,x.testBit i=(atN a.small r).testBit (e i)) ∧
      ∀ i j,edges (atN a.uncolored u) i j=edges (atN a.graphs r) (e i) (e j):=by
  have item:=((bounded_iff _ _).mp (((bounded_iff _ _).mp ok) u hu)) x hx
  dsimp only at item
  simp only [Bool.and_eq_true,decide_eq_true_eq] at item
  let s:=atN a.stageB (64*u+x)
  exact ⟨s/720,item.1.1,a.equiv p (s%720) (Nat.mod_lt _ (by decide)),item.1.2,item.2⟩

theorem Atlas.third (a:Atlas) (p:a.permCheck=true) (ok:a.thirdCheck=true)
    (r m:Nat) (hr:r<1031) (hm:m<64) (legal:goodMark (atN a.graphs r) (atN a.small r) m):
    ∃ t,t<5927 ∧ atN a.owners t=r ∧ ∃ e:Equiv.Perm (Fin 6),
      (∀ i:Fin 6,(atN a.small r).testBit i=(atN a.small r).testBit (e i)) ∧
      (∀ i j,edges (atN a.graphs r) i j=edges (atN a.graphs r) (e i) (e j)) ∧
      ∀ i:Fin 6,m.testBit i=(atN a.masks t).testBit (e i):=by
  have item:=((bounded_iff _ _).mp (((bounded_iff _ _).mp ok) r hr)) m hm
  dsimp only at item
  simp only [legal,if_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at item
  let s:=atN a.stageC (64*r+m)
  exact ⟨s/720,item.1.1.1.1,item.1.1.1.2,a.equiv p (s%720) (Nat.mod_lt _ (by decide)),item.1.1.2,item.1.2,item.2⟩
end SparseHalfSuite.ColoredCuts.MaskCode
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.bounded_iff
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.Atlas.first
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.Atlas.second
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.Atlas.third
