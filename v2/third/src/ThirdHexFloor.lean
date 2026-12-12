import ThirdHexFields
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


namespace Ground
variable (h : Ground E w t φ)
include h

theorem side_low (k : Fin 3) (b : Bool) {x : I} (hx : φ x=side k b) :
    hub φ w k≤fibreField E φ w x (side k (!b))+fibreField E φ w x (core k) := by
  let f:=fibreField E φ w x
  let p:=push φ w
  have cut : (∑ j∈choices k b,f j)=row (matrixOf E) w x := by
    rw [←fibre_ledger E φ w x]
    apply sum_subset (subset_univ _)
    intro j _ off
    apply fibre_miss
    intro y hy adj
    exact off ((side_options k b).2.2 _ (hx ▸ hy ▸ h.atlas.edge _ _ adj))
  have see {j : Fin 9} (adj : completePair (side k b) j) : f j=p j := by
    apply fibre_full
    intro y hy
    apply h.atlas.complete
    rwa [hx,hy]
  have roots:=h.triples (index k b)
  obtain ⟨eq,h₁,h₂⟩:=canonical_row k b
  rw [eq] at roots
  unfold value at roots
  rw [sum_insert h₁,sum_insert (by simpa using h₂ : after k b∉({core k}:Finset (Fin 9))),sum_singleton] at roots
  obtain ⟨hp,ha,hm⟩:=choice_diff k b
  unfold choices at cut
  rw [sum_insert hp,sum_insert ha,sum_insert (by simpa using hm : side k (!b)∉({core k}:Finset (Fin 9))),
    sum_singleton,see (side_options k b).1,see (side_options k b).2.1] at cut
  change p (core k)≤f (side k (!b))+f (core k)
  change p (prev k b)+(p (after k b)+p (core k))=1/3 at roots
  linarith only [cut,roots,h.low x]

theorem side_strict (k : Fin 3) (b : Bool) {x : I} (hx : φ x=side k b) :
    fibreField E φ w x (side k (!b))<wing φ w k := by
  have miss : ¬ E x (t (index k (!b))) := by
    intro edge
    have e:=(h.atlas.trace _ _).mpr (h.sy edge)
    rw [hx] at e
    apply (clean_indices k (!b)).2.1
    rwa [Bool.not_not]
  have cap:=field_gap (δ:=φ) h.pos miss
  rw [h.atlas.rooted,(clean_indices k (!b)).1,h.pair_mass] at cap
  exact cap

theorem outer (k : Fin 3) (live : RealEdge E φ k) :
    hub φ w (k+1)+hub φ w (k+2)<1/3 := by
  obtain ⟨x,y,edge⟩:=live
  have a:=h.side_low k false x.property
  have b:=h.side_low k true y.property
  have c:=h.side_strict k false x.property
  have d:=h.side_strict k true y.property
  have e:=anti (δ:=φ) h.sy h.tf h.law edge (core k)
  change _≤hub φ w k at e
  linarith only [a,b,c,d,e,h.split k]

theorem head_low (k : Fin 3) {z : I} (hz : φ z=core k) :
    2*wing φ w k-hub φ w k+gap E φ w k z≤
      fibreField E φ w z (first k)+fibreField E φ w z (last k) := by
  let f:=fibreField E φ w z
  have cut : (∑ j∈({first k,last k,core (k+1),core (k+2)}:Finset (Fin 9)),f j)=
      row (matrixOf E) w z := by
    rw [←fibre_ledger E φ w z]
    apply sum_subset (subset_univ _)
    intro j _ off
    apply fibre_miss
    intro y label edge
    exact off ((core_parts k).2 _ (hz ▸ label ▸ h.atlas.edge _ _ edge))
  obtain ⟨hl,hr,hc⟩:=core_distinct k
  rw [sum_insert hl,sum_insert hr,sum_insert (by simpa using hc :
    core (k+1)∉({core (k+2)}:Finset (Fin 9))),sum_singleton] at cut
  change f (first k)+(f (last k)+coreDegree E φ w k z)=_ at cut
  change _≤f (first k)+f (last k)
  unfold gap
  linarith only [h.split k,cut,h.low z]

theorem cap (k : Fin 3) (b : Bool) (x : I) :
    fibreField E φ w x (side k b)≤wing φ w k :=
  (field_cap h.law x _).trans_eq (h.pair_mass k b)

theorem gap_le (k : Fin 3) {z : I} (hz : φ z=core k) :
    gap E φ w k z≤hub φ w k := by
  have a : fibreField E φ w z (first k)≤wing φ w k:=h.cap k false z
  have b : fibreField E φ w z (last k)≤wing φ w k:=h.cap k true z
  linarith only [a,b,h.head_low k hz]

theorem gap_lt (k : Fin 3) {z : I} (hz : φ z=core k) (live : RealEdge E φ k) :
    gap E φ w k z<hub φ w k := by
  obtain ⟨x,y,e⟩:=live
  have a : fibreField E φ w z (first k)≤wing φ w k:=h.cap k false z
  have b : fibreField E φ w z (last k)≤wing φ w k:=h.cap k true z
  by_cases f : E z x.val
  · have c:=field_gap (δ:=φ) h.pos (show ¬E z y.val from fun d=>h.tf _ _ _ f e (h.sy d))
    rw [y.property] at c
    have p : push φ w (last k)=wing φ w k:=h.pair_mass k true
    linarith only [a,c,h.head_low k hz,p]
  · have c:=field_gap (δ:=φ) h.pos f
    rw [x.property] at c
    change _<wing φ w k at c
    linarith only [c,b,h.head_low k hz]
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.side_low
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.side_strict
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.outer
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.head_low
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.cap
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.gap_le
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.gap_lt
