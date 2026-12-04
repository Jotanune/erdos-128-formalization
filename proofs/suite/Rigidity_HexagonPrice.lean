import Rigidity_HexagonBlock
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def missMass (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (k : Fin 3) (z : I) :=
  omitted (fun i : Fibre φ (first k)=>w i.val) (fun j : Fibre φ (last k)=>w j.val)
    (seenFibre E φ z (first k)) (seenFibre E φ z (last k))

def RealEdge (E : I→I→Prop) (φ : I→Fin 9) (k : Fin 3) :=
  ∃ (i : Fibre φ (first k)) (j : Fibre φ (last k)),E i.val j.val

theorem clean_discount (sy : Symmetric E) {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ)
    (w : V I) (pos : ∀ i,0<w i) (k : Fin 3) (z : Fibre φ (core k))
    (h : CentreBlock (Fibre φ (first k)) (Fibre φ (last k)) (Fibre φ (core k)) (fun i j=>E i.val j.val)
      (fun i=>w i.val) (fun j=>w j.val) (fun v=>w v.val)
      (fun v=>seenFibre E φ v.val (first k)) (fun v=>seenFibre E φ v.val (last k))) :
    missMass E φ w k z.val<push φ w (last k) := by
  let i:=index k true
  let a:=first k
  let b:=last k
  let x : Fibre φ b:=⟨t i,(m.rooted _).trans (clean_indices k true).1⟩
  have isolated (y : Fibre φ a) : ¬E y.val x.val := by
    intro e;have seen:=(m.trace i y.val).mpr (sy e)
    rw [y.property] at seen;exact (clean_indices k true).2.1 seen
  have cheaper:=h.maximum z univ {x} (by intro y _ v hv;rw [mem_singleton.mp hv];exact isolated y)
  rw [sum_singleton] at cheaper
  let L:=seenFibre E φ z.val a
  let R:=seenFibre E φ z.val b
  have splitL:=sum_add_sum_compl L (fun i=>w i.val)
  have splitR:=sum_add_sum_compl R (fun j=>w j.val)
  change (∑ i : Fibre φ a,w i.val)+w x.val≤(∑ y∈L,w y.val)+∑ y∈R,w y.val at cheaper
  change (∑ i∈Lᶜ,w i.val)+(∑ j∈Rᶜ,w j.val)<push φ w b
  rw [←fibre_total];linarith only [cheaper,splitL,splitR,pos x.val]

theorem local_prices (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ)
    (w : V I) (pos : ∀ i,0<w i) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (k : Fin 3) (z₀ : Fibre φ (core k)) :
    ∃ r : ℝ,(∀ z : Fibre φ (core k),missMass E φ w k z.val=r) ∧ 0≤r ∧ r<push φ w (last k) ∧
      (RealEdge E φ k → push φ w (core k)/2≤r) ∧ (¬RealEdge E φ k → r=0) := by
  let a:=first k;let b:=last k;let c:=core k
  have h:=local_block sy tf m w pos reg high k
  obtain ⟨r,u,plan,cash,atHub,_,_,floor⟩:=opposite_block_budget (fun (i : Fibre φ a) (j : Fibre φ b)=>E i.val j.val)
    _ _ _ h.positiveL h.positiveR _ _ h.anti h.maximum h.row h.col
  have eq (z : Fibre φ c) : missMass E φ w k z.val=r:=(atHub z).symm
  have nonneg : 0≤r:=by rw [cash];exact sum_nonneg fun j _=>sum_nonneg fun i _=>plan.1 _
  refine ⟨r,eq,nonneg,(eq z₀) ▸ clean_discount sy m w pos k z₀ h,?_,?_⟩
  · intro edge;rw [←fibre_total];exact floor edge
  · intro none
    have off (i : Fibre φ a) (j : Fibre φ b) : u (i,j)=0:=plan.2.2.2 i j (fun e=>none ⟨i,j,e⟩)
    rw [cash];simp [incoming,off]
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.clean_discount
#print axioms SparseHalfSuite.Graphon.Hexagon.local_prices

