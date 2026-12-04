import Rigidity_HexagonLayers
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction ColourWalk
noncomputable section

theorem selected_mass {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (φ : I→K) (w : V I) (P : K→Prop) [DecidablePred P] :
    (∑ k with P k,push φ w k)=∑ i with P (φ i),w i := by
  have h:=push_test φ w (fun k=>if P k then 1 else 0)
  simpa [sum_filter,mul_ite] using h

theorem band_live {X : Type} [Fintype X] (g : X→Fin 6) (w : V X) (pos : ∀ i,0<w i) (i : Fin 6) :
    0<push g w i ↔ ∃ x,g x=i := by
  classical
  constructor
  · contrapose!;intro empty
    change (∑ x,if g x=i then w x else 0)≤0
    simp [empty]
  · rintro ⟨x,h⟩
    rw [←fibre_total];exact (pos x).trans_le (single_le_sum (f:=fun a : Fibre g i=>w a.val)
      (fun a _=>(pos a.val).le) (mem_univ (⟨x,h⟩ : Fibre g i)))

variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]

omit [DecidableRel E] in
theorem band_population {φ : I→Fin 9} (w : V I) (c : Fin 3)
    (col : ∀ x : CoreNode φ,x.1=paint c (band E φ x)) (j : Fin 3) :
    population (push (band E φ) (nodeMass φ w)) j=push φ w (core (c+j)) := by
  unfold population;rw [selected_mass,←node_class_sum]
  apply sum_congr _ (fun _ _=>rfl);ext x
  simp only [mem_filter,mem_univ,true_and]
  rw [col]
  change 0+step _=j ↔ c+step _=c+j
  rw [zero_add,add_right_inj]

theorem band_degree {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ) (w : V I)
    (adj : ∀ x y : CoreNode φ,E x.2.val y.2.val ↔ levelAdj (band E φ x) (band E φ y)) (x : CoreNode φ) :
    ColourWalk.degree (push (band E φ) (nodeMass φ w)) (band E φ x)=coreDegree E φ w x.1 x.2.val := by
  unfold ColourWalk.degree;rw [←level_rows,selected_mass,←node_degree m w x]
  apply sum_congr _ (fun _ _=>rfl);ext y
  simp only [mem_filter,mem_univ,true_and];exact (adj x y).symm

omit [DecidableRel E] in
theorem band_prefix {φ : I→Fin 9} (w : V I) (pos : ∀ i,0<w i) (short : ∀ v,¬arrives (arc E φ) 6 v)
    (j i : Fin 6) (le : i≤j) (h : 0<push (band E φ) (nodeMass φ w) j) : 0<push (band E φ) (nodeMass φ w) i := by
  have live:=band_live (band E φ) (nodeMass φ w) (fun x=>pos x.2.val)
  obtain ⟨x,hi⟩:=(live j).mp h
  have atj:=congrArg Fin.val hi
  obtain ⟨y,eq⟩:=earlier_level short x (n:=i.val) ((show i.val≤j.val from le).trans (show j.val≤level (arc E φ) x from atj.symm.le))
  exact (live i).mpr ⟨y,Fin.ext eq⟩
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.selected_mass
#print axioms SparseHalfSuite.Graphon.Hexagon.band_live
#print axioms SparseHalfSuite.Graphon.Hexagon.band_population
#print axioms SparseHalfSuite.Graphon.Hexagon.band_degree
#print axioms SparseHalfSuite.Graphon.Hexagon.band_prefix
