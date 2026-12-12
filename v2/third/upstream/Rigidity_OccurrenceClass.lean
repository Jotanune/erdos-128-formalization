import Rigidity_OccurrenceParity
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K]

theorem exact_degree_maximal {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (w : V I) (positive : ∀ i,0<w i) {d : ℝ} (reg : ∀ i,row (matrixOf E) w i=d)
    (high : ∀ S : Finset I,Independent E S → value w S≤d) :
    ∀ i j,i≠j → ¬E i j → ∃ k,E i k ∧ E j k := by
  classical
  intro i j _ no
  by_contra miss
  let S:=univ.filter (E i)
  have size : value w S=d := by simpa [S,value,row,matrixOf,Finset.sum_filter] using reg i
  have stable : Independent E (insert j S) := by
    intro a ha b hb edge
    rcases mem_insert.mp ha with rfl|a' <;> rcases mem_insert.mp hb with rfl|b'
    · exact ir _ edge
    · exact miss ⟨_,(mem_filter.mp b').2,edge⟩
    · exact miss ⟨_,(mem_filter.mp a').2,sy edge⟩
    · exact tf i a b (mem_filter.mp a').2 edge (sy (mem_filter.mp b').2)
  have cap:=high _ stable
  have jn : j∉S := fun h=>no (mem_filter.mp h).2
  change (∑ u∈insert j S,w u)≤d at cap
  rw [sum_insert jn] at cap;change w j+value w S≤d at cap;rw [size] at cap
  linarith only [cap,positive j]

/-- A complete blow-up of a regulator with total weight three times its
row sum minus one cannot support a probability law of degree one third. -/
theorem incompatible_regulator [DecidableEq K] (A : M K) (sy : symm A) (φ : I→K) (onto : Function.Surjective φ)
    (w : V I) (prob : capacities w) (reg : ∀ i,row (fun i j=>A (φ i) (φ j)) w i=1/3)
    (Ω : V K) (k : ℝ) (total : ∑ i,Ω i=3*k-1) (flat : ∀ i,row A Ω i=k) : False := by
  let q:=push φ w
  have qp:=push_capacity φ prob
  have qflat (j : K) : row A q j=1/3 := by
    obtain ⟨i,rfl⟩:=onto j
    have bill : row A q (φ i)=row (fun i j=>A (φ i) (φ j)) w i := by
      simpa only [row,mul_comm] using push_test φ w (A (φ i))
    exact bill.trans (reg i)
  have swap:=form_symm sy q Ω
  change (∑ j,q j*row A Ω j)=∑ j,Ω j*row A q j at swap
  simp_rw [flat,qflat] at swap;rw [←sum_mul,←sum_mul,show (∑ j,q j)=1 from qp.2,total] at swap
  linarith

def FourOccurrenceProperty (E : I→I→Prop) [DecidableRel E] : Prop :=
  ∀ m : ℕ,1≤m → m≤4 → ∀ tuple : Fin (3*m)→I, ∃ i,m<(univ.filter (fun j=>E (tuple j) i)).card

/-- Finite graph classification and the order/row-sum identities on its
Andrásfai and Vega targets. All weights in this input belong to the
targets; no sparse-half conclusion or weight on the source occurs. -/
def RegulatedFourTargets : Prop :=
  ∀ (I : Type) [Fintype I] (E : I→I→Prop) [DecidableRel E],Symmetric E → Irreflexive E → TriangleFree E →
    (∀ i j,i≠j → ¬E i j → ∃ k,E i k ∧ E j k) → FourOccurrenceProperty E →
    ∃ (K : Type) (_ : Fintype K) (A : M K) (φ : I→K),Function.Surjective φ ∧ symm A ∧
      (∀ i j,matrixOf E i j=A (φ i) (φ j)) ∧ ∃ (Ω : V K) (k : ℝ),(∑ i,Ω i)=3*k-1 ∧ ∀ i,row A Ω i=k

theorem finite_occurrence_witness (classification : RegulatedFourTargets)
    {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (w : V I) (prob : capacities w) (positive : ∀ i,0<w i)
    (reg : ∀ i,row (matrixOf E) w i=1/3) (high : ∀ S : Finset I,Independent E S → value w S≤1/3) :
    ∃ m : ℕ,(m=2 ∨ m=4) ∧ ∃ tuple : Fin (3*m)→I,∀ i,(univ.filter (fun j=>E (tuple j) i)).card=m := by
  classical
  have no : ¬FourOccurrenceProperty E := by
    intro d4
    obtain ⟨K,fin,A,φ,sur,sym,adj,Ω,k,total,flat⟩:=classification I E sy ir tf (exact_degree_maximal sy ir tf w positive reg high) d4
    letI : Fintype K:=fin
    have eq : matrixOf E=fun i j=>A (φ i) (φ j) := by funext i j;exact adj i j
    exact incompatible_regulator A sym φ sur w prob (eq ▸ reg) Ω k total flat
  unfold FourOccurrenceProperty at no;push_neg at no
  obtain ⟨m,lo,hi,t,cap⟩:=no
  have sz : Fintype.card (Fin (3*m))=3*m := Fintype.card_fin _
  exact ⟨m,(even_occurrence_type sy ir w prob positive reg lo hi sz t cap).1,t,
    occurrence_saturation w prob positive reg sz t cap⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.exact_degree_maximal
#print axioms SparseHalfSuite.Graphon.incompatible_regulator
#print axioms SparseHalfSuite.Graphon.finite_occurrence_witness
