import Rigidity_HexagonFields
import Rigidity_FibrePair
import Rigidity_KonigTwoBlocks
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem local_block (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (pos : ∀ i,0<w i) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (k : Fin 3) :
    let a:=first k;let b:=last k;let c:=core k
    CentreBlock (Fibre φ a) (Fibre φ b) (Fibre φ c) (fun i j=>E i.val j.val)
      (fun i=>w i.val) (fun j=>w j.val) (fun z=>w z.val)
      (fun z=>seenFibre E φ z.val a) (fun z=>seenFibre E φ z.val b) := by
  intro a b c
  have swap (i : I) (l : Fin 9) : (∑ z : Fibre φ l with E z.val i,w z.val)=fibreField E φ w i l := by
    rw [sum_filter];apply sum_congr rfl;intro z _
    by_cases h : E i z.val
    · simp [h,sy h]
    · have off : ¬E z.val i:=fun e=>h (sy e);simp [h,off]
  refine ⟨fun i=>pos _,fun j=>pos _,?_,?_,?_,?_⟩
  · intro z i hi j hj e;exact tf z.val i.val j.val (mem_filter.mp hi).2 e (sy (mem_filter.mp hj).2)
  · intro z U V' clean
    apply slice_maximum sy tf φ w z.val (reg _) high (hub_indices k).2.2.1 _ _ U V' clean
    · intro i j same e;have dis:=m.edge i j e
      rcases same with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] at dis <;> exact distinct_patterns _ dis
    · intro i j loc hub lj rj e
      have dis:=m.edge z.val j hub;rw [z.property] at dis
      exact core_separation k _ _ loc dis lj rj (m.edge i j e)
  · intro i
    have d:=side_degree m w reg k false i
    have centre : (∑ z : Fibre φ c with i∈seenFibre E φ z.val a,w z.val)=fibreField E φ w i.val c := by
      simpa only [seenFibre,mem_filter,mem_univ,true_and] using swap i.val c
    rw [centre,fibre_total];change (∑ j : Fibre φ b with E i.val j.val,w j.val)+_=_
    rw [sum_filter];exact d
  · intro j
    have d:=side_degree m w reg k true j
    have centre : (∑ z : Fibre φ c with j∈seenFibre E φ z.val b,w z.val)=fibreField E φ w j.val c := by
      simpa only [seenFibre,mem_filter,mem_univ,true_and] using swap j.val c
    change (∑ i : Fibre φ a with E i.val j.val,w i.val)+_=_
    rw [centre,swap,fibre_total];exact d

theorem core_maximum (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (k : Fin 3) (z : Fibre φ (core k))
    (U : Finset (Fibre φ (core (k+1)))) (V' : Finset (Fibre φ (core (k+2))))
    (anti : ∀ i∈U,∀ j∈V',¬E i.val j.val) :
    (∑ i∈U,w i.val)+(∑ j∈V',w j.val)≤
    (∑ i∈seenFibre E φ z.val (core (k+1)),w i.val)+∑ j∈seenFibre E φ z.val (core (k+2)),w j.val := by
  apply slice_maximum sy tf φ w z.val (reg _) high (core_parts k).1 _ _ U V' anti
  · intro i j same e;have dis:=m.edge i j e
    rcases same with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] at dis <;> exact distinct_patterns _ dis
  · intro i j loc hub lj rj e
    have dis:=m.edge z.val j hub;rw [z.property] at dis
    exact core_replacement k _ _ loc dis lj rj (m.edge i j e)
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.local_block
#print axioms SparseHalfSuite.Graphon.Hexagon.core_maximum

