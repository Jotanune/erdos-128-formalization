import Rigidity_HexagonFourBands
import Rigidity_HexagonTwoChart
import Rigidity_KonigHubPair
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon.Two
open Minimum PathStructure DegreeReduction Transport ColourWalk
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem active_sites (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k))
    {d : Fin 3} (bands : FourBands E φ w d) (k : Fin 3) (ne : k≠d) (hit : RealEdge E φ k) :
    ∃ (q : Bool→I) (h : Bool→Fibre φ (core k)),(∀ s,φ (q s)=side k s) ∧ E (q false) (q true) ∧
      ∀ a s,E (h a).val (q s) ↔ a=s := by
  classical
  obtain ⟨x,y,e⟩:=hit
  have tight:=bands.price k ne (z k)
  rw [←fibre_total] at tight
  have bi:=balanced_edge (local_block sy tf m w pos reg high k) (z k) tight e
  let bit (u : Fibre φ (core k)):=decide (E u.val x.val)
  have row : (∑ u with bit u=true,w u.val)=(∑ u : Fibre φ (core k),w u.val)/2 := by
    simpa [bit,seenFibre] using bi.1
  obtain ⟨v,opp,_⟩:=opposite_signatures (fun u : Fibre φ (core k)=>w u.val) (fun u=>pos _) bit bit row row (z k)
  have both (b : Bool) : ∃ u,bit u=b := by
    by_cases h : bit (z k)=b
    · exact ⟨z k,h⟩
    · exact ⟨v,opp.trans (by revert h;cases bit (z k) <;> cases b <;> decide)⟩
  choose hub signature using both
  let q (s : Bool):=if s then y.val else x.val
  refine ⟨q,fun a=>hub (!a),?_,e,?_⟩
  · intro s;cases s
    · exact x.property
    · exact y.property
  · intro a s
    have left : E (hub (!a)).val x.val ↔ a=false := by
      calc
        _ ↔ bit (hub (!a))=true := by simp [bit]
        _ ↔ _ := by rw [signature];cases a <;> decide
    cases s
    · exact left
    · have right : E (hub (!a)).val y.val ↔ ¬E (hub (!a)).val x.val:=by simpa [seenFibre] using bi.2 (hub (!a))
      change E _ y.val ↔ _;rw [right,left];cases a <;> decide

theorem chart_sites (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k))
    {d : Fin 3} (bands : FourBands E φ w d) (act₁ : RealEdge E φ (d+1)) (act₂ : RealEdge E φ (d+2)) :
    ∃ (q : Pair→I) (h : Hub→CoreNode φ),(∀ p,φ (q p)=side (block d p.1) p.2) ∧
      (∀ a,E (q (a,false)) (q (a,true))) ∧ (∀ h',band E φ (h h')=height h') ∧
      ∀ a u s,E (h (.inr (a,u))).2.val (q (a,s)) ↔ u=s := by
  have active (a : Bool) : RealEdge E φ (block d a):=by cases a <;> assumption
  have ne (a : Bool) : block d a≠d:=(by decide : ∀ k a,block k a≠k) d a
  choose q h tags edges signs using fun a=>active_sites sy tf m w pos reg high z bands (block d a) (ne a) (active a)
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩:=bands.ends
  let select : Hub→CoreNode φ:=Sum.elim (fun s=>if s then r else l) (fun p=>⟨block d p.1,h p.1 p.2⟩)
  refine ⟨fun p=>q p.1 p.2,select,fun p=>tags _ _,edges,?_,signs⟩
  intro u;rcases u with s|p
  · cases s
    · exact hl
    · exact hr
  · have eq:=bands.colours (select (.inr p))
    apply ranks d p.1 _ (bands.small _) eq.symm
end
end SparseHalfSuite.Graphon.Hexagon.Two
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.active_sites
#print axioms SparseHalfSuite.Graphon.Hexagon.Two.chart_sites
