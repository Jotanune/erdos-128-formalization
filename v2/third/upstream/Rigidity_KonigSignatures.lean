import Rigidity_KonigTwoBlocks
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J]

theorem half_centre_row {E : I→J→Prop} [DecidableRel E] {a : V I} {b : V J} {c : V Z}
    {X : Z→Finset I} {Y : Z→Finset J} (h : CentreBlock I J Z E a b c X Y)
    (z₀ : Z) (tightCost : omitted a b (X z₀) (Y z₀)=(∑ z,c z)/2)
    (i : I) (active : ∃ t,E i t) : (∑ z with i∈X z,c z)=(∑ z,c z)/2 := by
  obtain ⟨u,plan,tight,sl,st⟩:=maximum_neighbour_transport E a b (fun v=>(h.positiveL v).le)
    (fun v=>(h.positiveR v).le) X Y h.anti h.maximum
  have saturated:=opposite_saturation E a b c h.positiveL h.positiveR X Y u plan sl st h.row h.col
  have biclique:=(block_price h ⟨i,active⟩ z₀).2 tightCost
  have same : (∑ t with E i t,b t)=∑ t,incoming u t := by
    rw [sum_filter];apply sum_congr rfl;intro t _
    by_cases edge : E i t
    · simp [edge,(saturated i t edge).2]
    · have off (s : I) : ¬E s t := fun e=>edge (biclique i t active ⟨s,e⟩)
      simp [edge,incoming,fun s=>plan.2.2.2 s t (off s)]
  have count : (∑ t,incoming u t)=omitted a b (X z₀) (Y z₀):=tight z₀
  linarith only [h.row i,same,count,tightCost]

def signatureMass (c : V Z) (s t : Z→Bool) (i j : Bool) := ∑ z with s z=i ∧ t z=j,c z

theorem opposite_signatures (c : V Z) (positive : ∀ z,0<c z) (s t : Z→Bool)
    (sh : (∑ z with s z=true,c z)=(∑ z,c z)/2) (th : (∑ z with t z=true,c z)=(∑ z,c z)/2)
    (z : Z) : ∃ z',s z'= !s z ∧ t z'= !t z := by
  classical
  have line (S T : Z→Bool) (a : Bool) : (∑ z with S z=a,c z)=signatureMass c S T a true+signatureMass c S T a false := by
    simp only [signatureMass,sum_filter,←sum_add_distrib];apply sum_congr rfl;intro j _
    cases S j <;> cases T j <;> cases a <;> simp
  have mirror (a b : Bool) : signatureMass c t s a b=signatureMass c s t b a := by
    simp only [signatureMass,and_comm]
  have total : (∑ z with s z=true,c z)+(∑ z with s z=false,c z)=∑ z,c z := by
    simp only [sum_filter,←sum_add_distrib];apply sum_congr rfl;intro j _;cases s j <;> simp
  have flip (a b : Bool) : signatureMass c s t a b=signatureMass c s t (!a) (!b) := by
    have q:=line s t true;have r:=line s t false;have v:=line t s true;rw [mirror,mirror] at v
    cases a <;> cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [q,r,v,sh,th,total]
  have here : c z≤signatureMass c s t (s z) (t z) := single_le_sum (f:=c) (fun j _=>(positive j).le)
    (mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩)
  by_contra! none
  have empty : (univ.filter (fun j=>s j= !s z ∧ t j= !t z))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr;intro j ht'
    exact none j (mem_filter.mp ht').2.1 (mem_filter.mp ht').2.2
  rw [flip] at here;unfold signatureMass at here;rw [empty,sum_empty] at here;exact (positive z).not_ge here
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.half_centre_row
#print axioms SparseHalfSuite.Transport.opposite_signatures

