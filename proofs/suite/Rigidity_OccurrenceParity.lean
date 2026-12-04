import Rigidity_FiniteMarkedLimit
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]

omit [LinearOrder J] in
/-- At exact regularity the upper bound on the number of tuple neighbours
is saturated at every positive site, including repeated occurrences. -/
theorem occurrence_saturation {E : I→I→Prop} [DecidableRel E] (w : V I)
    (prob : capacities w) (positive : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    {m : ℕ} (size : Fintype.card J=3*m) (tuple : J→I)
    (cap : ∀ i,(univ.filter (fun j=>E (tuple j) i)).card≤m) :
    ∀ i,(univ.filter (fun j=>E (tuple j) i)).card=m := by
  let c (i : I):=(univ.filter (fun j=>E (tuple j) i)).card
  have count i : (c i:ℝ)=∑ j,matrixOf E (tuple j) i := by
    unfold c;rw [card_filter];push_cast;rfl
  have avg : (∑ i,w i*(c i:ℝ))=m := by
    simp_rw [count,mul_sum];rw [Finset.sum_comm]
    have rowVal j : (∑ i,w i*matrixOf E (tuple j) i)=1/3 := by
      simpa only [row,mul_comm] using reg (tuple j)
    simp_rw [rowVal];simp [size];ring
  have zero : (∑ i,w i*((m:ℝ)-(c i:ℝ)))=0 := by
    simp_rw [mul_sub];rw [sum_sub_distrib,←sum_mul,prob.2,one_mul,avg];ring
  have non i : 0≤w i*((m:ℝ)-(c i:ℝ)) := mul_nonneg (prob.1 i) (sub_nonneg.mpr (by exact_mod_cast cap i))
  have vanish:=(Finset.sum_eq_zero_iff_of_nonneg (fun i _=>non i)).mp zero
  intro i
  have h := (mul_eq_zero.mp (vanish i (mem_univ i))).resolve_left (positive i).ne'
  exact_mod_cast (sub_eq_zero.mp h).symm

theorem finite_occurrence_edges {E : J→J→Prop} [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) :
    (∑ i,(univ.filter (fun j=>E i j)).card)=2*(∑ i,∑ j,if i<j ∧ E i j then 1 else 0) := by
  let f (i j : J) : ℕ:=if i<j ∧ E i j then 1 else 0
  have split (i j : J) : (if E i j then (1:ℕ) else 0)=f i j+f j i := by
    rcases lt_trichotomy i j with l|eq|r
    · by_cases edge : E i j <;> simp [f,l,l.asymm,edge]
    · subst j;simp [f,ir i]
    · have equiv : E j i ↔ E i j := ⟨fun h=>sy h,fun h=>sy h⟩
      by_cases edge : E i j <;> simp [f,r,r.asymm,equiv,edge]
  simp only [card_filter,split,sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j=>f j i)]
  change (∑ i,∑ j,f i j)+(∑ i,∑ j,f i j)=2*(∑ i,∑ j,f i j)
  omega

theorem even_occurrence_type {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (w : V I) (prob : capacities w) (positive : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    {m : ℕ} (lo : 1≤m) (hi : m≤4) (size : Fintype.card J=3*m) (tuple : J→I)
    (cap : ∀ i,(univ.filter (fun j=>E (tuple j) i)).card≤m) :
    (m=2 ∨ m=4) ∧ ∀ j,(univ.filter (fun k=>E (tuple j) (tuple k))).card=m := by
  let F (i j : J):=E (tuple i) (tuple j)
  letI : DecidableRel F:=fun i j=>inferInstanceAs (Decidable (E (tuple i) (tuple j)))
  have count:=occurrence_saturation w prob positive reg size tuple cap
  have same (j : J) : (univ.filter (fun k=>F j k)).card=m := by
    rw [←count (tuple j)];congr 1;ext k;simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h=>sy h,fun h=>sy h⟩
  have total:=finite_occurrence_edges (E:=F) (fun _ _ h=>sy h) (fun i=>ir (tuple i))
  simp_rw [same] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,size] at total
  refine ⟨?_,same⟩
  interval_cases m <;> omega
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.occurrence_saturation
#print axioms SparseHalfSuite.Graphon.finite_occurrence_edges
#print axioms SparseHalfSuite.Graphon.even_occurrence_type
