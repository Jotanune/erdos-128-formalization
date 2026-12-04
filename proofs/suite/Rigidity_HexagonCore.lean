import Rigidity_HexagonPrice
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def coreDegree (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (k : Fin 3) (z : I):=
  fibreField E φ w z (core (k+1))+fibreField E φ w z (core (k+2))
theorem core_distinct : ∀ k,first k∉({last k,core (k+1),core (k+2)}:Finset (Fin 9)) ∧
  last k∉({core (k+1),core (k+2)}:Finset (Fin 9)) ∧ core (k+1)≠core (k+2) := by decide +kernel
theorem cyclic_mass (w : V (Fin 9)) (k : Fin 3) : w (core k)+w (core (k+1))+w (core (k+2))=totalCore w := by
  fin_cases k <;> first | rfl | change w 7+w 8+w 6=w 6+w 7+w 8;ring | change w 8+w 6+w 7=w 6+w 7+w 8;ring

omit [DecidableEq I] in
theorem seen_price (φ : I→Fin 9) (w : V I) (z : I) (j : Fin 9) :
    (∑ i∈seenFibre E φ z j,w i.val)=fibreField E φ w z j := by simp [seenFibre,fibreField,sum_filter]

theorem core_degree {t : Fin 6→I} {φ : I→Fin 9} (m : Classes E t φ)
    (w : V I) (law : capacities w) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (k : Fin 3) (z : Fibre φ (core k)) :
    coreDegree E φ w k z.val=totalCore (push φ w)-2*push φ w (core k)+missMass E φ w k z.val := by
  let f:=fibreField E φ w z.val
  let p:=push φ w
  have cut : (∑ j∈({first k,last k,core (k+1),core (k+2)}:Finset (Fin 9)),f j)=row (matrixOf E) w z.val := by
    rw [←fibre_ledger E φ w z.val]
    apply sum_subset (subset_univ _);intro j _ off;apply fibre_miss;intro y label edge
    have d:=m.edge _ _ edge;rw [z.property,label] at d;exact off ((core_parts k).2 _ d)
  obtain ⟨hl,hr,hc⟩:=core_distinct k
  rw [sum_insert hl,sum_insert hr,sum_insert (by simpa using hc : core (k+1)∉({core (k+2)}:Finset (Fin 9))),sum_singleton,reg] at cut
  have compl (i : Fin 9) : f i+(∑ x∈(seenFibre E φ z.val i)ᶜ,w x.val)=p i := by
    dsimp only [p,f];rw [←fibre_total,←seen_price];apply sum_add_sum_compl
  obtain ⟨eq,_⟩:=hexagon_masses m w law reg high
  obtain ⟨l,r⟩:=eq k
  change p (first k)=p (core k)+(1/6-totalCore p/2) at l
  change p (last k)=p (core k)+(1/6-totalCore p/2) at r
  change f (core (k+1))+f (core (k+2))=totalCore p-2*p (core k)+
    ((∑ x∈(seenFibre E φ z.val (first k))ᶜ,w x.val)+∑ x∈(seenFibre E φ z.val (last k))ᶜ,w x.val)
  linarith only [cut,l,r,compl (first k),compl (last k)]

theorem core_pair_edge (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ x,0<w x) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (k : Fin 3) (z : Fibre φ (core k)) :
    ∃ (i : Fibre φ (core (k+1))) (j : Fibre φ (core (k+2))),E i.val j.val := by
  by_contra! none
  let p:=push φ w
  have highDegree:=core_maximum sy tf m w reg high k z univ univ (by intro i _ j _;exact none i j)
  rw [fibre_total,fibre_total,seen_price,seen_price] at highDegree
  change p (core (k+1))+p (core (k+2))≤coreDegree E φ w k z.val at highDegree
  rw [core_degree m w law reg high k z] at highDegree
  have lower:=clean_discount sy m w pos k z (local_block sy tf m w pos reg high k)
  obtain ⟨eq,tot⟩:=hexagon_masses m w law reg high
  have mass : p (last k)=p (core k)+(1/6-totalCore p/2):=(eq k).2
  change 1/3≤totalCore p at tot
  linarith only [highDegree,lower,mass,tot,cyclic_mass p k]
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.core_distinct
#print axioms SparseHalfSuite.Graphon.Hexagon.cyclic_mass
#print axioms SparseHalfSuite.Graphon.Hexagon.seen_price
#print axioms SparseHalfSuite.Graphon.Hexagon.core_degree
#print axioms SparseHalfSuite.Graphon.Hexagon.core_pair_edge

