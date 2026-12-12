import Rigidity_HexagonThree
import Rigidity_KonigHubPair
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem inactive (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (k : Fin 3)
    (z : Fibre φ (core k)) (off : ¬RealEdge E φ k) : missMass E φ w k z.val=0 := by
  obtain ⟨r,constant,_,_,_,none⟩:=local_prices sy tf m w pos reg high k z
  exact (constant z).trans (none off)

theorem core_lower (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (k : Fin 3) (z : Fibre φ (core k)) :
    push φ w (core (k+1))≤coreDegree E φ w k z.val ∧ push φ w (core (k+2))≤coreDegree E φ w k z.val := by
  have bound:=core_maximum sy tf m w reg high k z
  have l:=bound univ ∅ (by simp);have r:=bound ∅ univ (by simp)
  simp only [sum_empty,zero_add,add_zero,fibre_total,seen_price] at l r
  exact ⟨l,r⟩

theorem single_mass_eq (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k)) (k : Fin 3)
    (off₁ : ¬RealEdge E φ (k+1)) (off₂ : ¬RealEdge E φ (k+2)) :
    push φ w (core (k+1))=push φ w (core (k+2)) := by
  have a:=(core_lower sy tf m w reg high (k+1) (z _)).2
  have b:=(core_lower sy tf m w reg high (k+2) (z _)).1
  obtain ⟨_,x,y,_⟩:=rotation k
  rw [x,core_degree m w law reg high,inactive sy tf m w pos reg high _ _ off₁] at a
  rw [y,core_degree m w law reg high,inactive sy tf m w pos reg high _ _ off₂] at b
  linarith only [a,b,cyclic_mass (push φ w) k]

theorem second_block (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k)) (k : Fin 3)
    (off₁ : ¬RealEdge E φ (k+1)) (off₂ : ¬RealEdge E φ (k+2)) :
    let a:=core (k+1);let b:=core (k+2);let c:=core k
    CentreBlock (Fibre φ a) (Fibre φ b) (Fibre φ c) (fun i j=>E i.val j.val)
      (fun i=>w i.val) (fun j=>w j.val) (fun v=>w v.val)
      (fun v=>seenFibre E φ v.val a) (fun v=>seenFibre E φ v.val b) := by
  intro a b c
  have eq:=single_mass_eq sy tf m w law pos reg high z k off₁ off₂
  have ledger:=cyclic_mass (push φ w) k
  have swap (i : I) (l : Fin 9) : (∑ u : Fibre φ l with E u.val i,w u.val)=fibreField E φ w i l := by
    rw [sum_filter];apply sum_congr rfl;intro u _
    by_cases h : E i u.val
    · simp [h,sy h]
    · have off : ¬E u.val i:=fun e=>h (sy e);simp [h,off]
  refine ⟨fun i=>pos _,fun j=>pos _,?_,?_,?_,?_⟩
  · intro v i l j r e;exact tf v.val i.val j.val (mem_filter.mp l).2 e (sy (mem_filter.mp r).2)
  · exact fun v=>core_maximum sy tf m w reg high k v
  · intro i
    have d:=core_degree m w law reg high (k+1) i
    rw [inactive sy tf m w pos reg high _ i off₁] at d
    unfold coreDegree at d;rw [(rotation k).1,(rotation k).2.1] at d
    have hub : (∑ v : Fibre φ c with i∈seenFibre E φ v.val a,w v.val)=fibreField E φ w i.val c := by
      simpa only [seenFibre,mem_filter,mem_univ,true_and] using swap i.val c
    rw [hub,fibre_total,sum_filter];change fibreField E φ w i.val (core (k+2))+fibreField E φ w i.val (core k)=push φ w (core k)
    linarith only [d,eq,ledger]
  · intro j
    have d:=core_degree m w law reg high (k+2) j
    rw [inactive sy tf m w pos reg high _ j off₂] at d
    unfold coreDegree at d;rw [(rotation k).2.2.1,(rotation k).2.2.2] at d
    have hub : (∑ v : Fibre φ c with j∈seenFibre E φ v.val b,w v.val)=fibreField E φ w j.val c := by
      simpa only [seenFibre,mem_filter,mem_univ,true_and] using swap j.val c
    change (∑ i : Fibre φ a with E i.val j.val,w i.val)+_=_
    rw [hub,swap,fibre_total]
    change fibreField E φ w j.val (core (k+1))+fibreField E φ w j.val (core k)=push φ w (core k)
    linarith only [d,eq,ledger]
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.inactive
#print axioms SparseHalfSuite.Graphon.Hexagon.core_lower
#print axioms SparseHalfSuite.Graphon.Hexagon.single_mass_eq
#print axioms SparseHalfSuite.Graphon.Hexagon.second_block

