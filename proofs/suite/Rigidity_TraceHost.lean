import Rigidity_PurchaseHost
open Finset R3Spectral
namespace SparseHalfSuite.FiniteRows
open Minimum PathStructure DegreeReduction Pairs
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def label (A P Q r s : Finset I) (i : I) : Fin 7 :=
  if i∈A then if i∈r then (if i∈s then 5 else 3) else (if i∈s then 4 else 2)
  else if i∈P then 0 else if i∈Q then 1 else 6

theorem price_sym {i j : Fin 7} (h : priceEdge i j) : priceEdge j i := by
  unfold priceEdge at *;tauto

omit [Fintype I] in
theorem label_hom (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (A P Q r s : Finset I)
    (stable : Independent E A) (outer : Independent E (P∪Q))
    (p : ∀ i∈P,traceRow E A i=r) (q : ∀ i∈Q,traceRow E A i=s) :
    ∀ i j,E i j → priceEdge (label A P Q r s i) (label A P Q r s j) := by
  have mixed i j (oi : i∉A) (aj : j∈A) (edge : E i j) : priceEdge (label A P Q r s i) (label A P Q r s j) := by
    have row : j∈traceRow E A i := mem_filter.mpr ⟨aj,edge⟩
    by_cases pi : i∈P
    · rw [p i pi] at row;by_cases sj : j∈s <;> simp [label,oi,aj,pi,row,sj,priceEdge]
    · by_cases qi : i∈Q
      · rw [q i qi] at row;by_cases rj : j∈r <;> simp [label,oi,aj,pi,qi,row,rj,priceEdge]
      · simp [label,oi,pi,qi,priceEdge]
  intro i j e
  by_cases ai : i∈A
  · by_cases aj : j∈A
    · exact (stable _ ai _ aj e).elim
    · exact price_sym (mixed j i aj ai (sy e))
  · by_cases aj : j∈A
    · exact mixed i j ai aj e
    · by_cases first : i∈P∪Q
      · have second : j∉P∪Q := fun h=>outer _ first _ h e
        have both := not_or.mp (mt mem_union.mpr second)
        simp [label,aj,both.1,both.2,priceEdge]
      · have both := not_or.mp (mt mem_union.mpr first)
        simp [label,ai,both.1,both.2,priceEdge]

theorem label_masses (w : V I) (A P Q r s : Finset I) (pr : Disjoint A P) (qs : Disjoint A Q)
    (pq : Disjoint P Q) (rs : r⊆A) (ss : s⊆A) :
    ∀ k : Fin 6,push (label A P Q r s) w k.castSucc=
      (![value w P,value w Q,value w (A\(r∪s)),value w (r\s),value w (s\r),value w (r∩s)]: Fin 6→ℝ) k := by
  let sets : Fin 6→Finset I := ![P,Q,A\(r∪s),r\s,s\r,r∩s]
  have code (k : Fin 6) (i : I) : label A P Q r s i=k.castSucc ↔ i∈sets k := by
    have ap : i∈A → i∈P → False := fun x y=>disjoint_left.mp pr x y
    have aq : i∈A → i∈Q → False := fun x y=>disjoint_left.mp qs x y
    have pp : i∈P → i∈Q → False := fun x y=>disjoint_left.mp pq x y
    have x : i∈r → i∈A := fun h=>rs h
    have y : i∈s → i∈A := fun h=>ss h
    fin_cases k <;> simp only [sets,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons,
      mem_sdiff,mem_union,mem_inter,label] <;> split_ifs <;> simp_all
  have bill k : push (label A P Q r s) w (Fin.castSucc k)=value w (sets k) := by
    unfold push value;simp_rw [code];rw [sum_ite_mem,univ_inter]
  intro k;fin_cases k <;> exact bill _
end
end SparseHalfSuite.FiniteRows
#print axioms SparseHalfSuite.FiniteRows.price_sym
#print axioms SparseHalfSuite.FiniteRows.label_hom
#print axioms SparseHalfSuite.FiniteRows.label_masses
