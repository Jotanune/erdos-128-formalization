import Main_RegionalConnected
import Main_RegionalTwoCore
import Main_RegionalPeel
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open Cuts Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def orientedMinimum (E : I→I→Prop) [DecidableRel E] (w : V I) (X : Finset I) : Prop :=
  value w X≤value w Xᶜ ∧ ∀ S,insideCost (matrixOf E) w X ≤ insideCost (matrixOf E) w S

def strictWedge (E : I→I→Prop) [DecidableRel E] (w : V I) : Prop :=
  ∀ X,orientedMinimum E w X →
    let i := insideCost (matrixOf E) w X
    let P := energy (matrixOf E) w
    411/10000 < i ∧ i ≤ 2/47 ∧ 151/1000 < P ∧ P ≤ 3197/20000 ∧
    2/47 < i+(3/20)*(P-151/1000) ∧ 3/8<value w X ∧ value w X<4339/10000

def connectedTest (E : I→I→Prop) [DecidableRel E] (w : V I) (X : Finset I) (loss : ℝ) : Prop :=
  let K := peeled E w X
  ∃ A B, A∪B=K ∧ Disjoint A B ∧ Independent E A ∧ Independent E B ∧
    connectedOn E K ∧ value w (X∪K)ᶜ≤loss ∧ value w A≤3/10 ∧ value w B≤3/10 ∧
    (∀ i∈A,1/10<value w (traceRow E B i)) ∧ (∀ i∈B,1/10<value w (traceRow E A i)) ∧
    (∀ i∈K,(value w X-11/500)/2≤value w (traceRow E X i)) ∧ ∃ u∈A,∃ v∈B,E u v

def twoTest (E : I→I→Prop) [DecidableRel E] (w : V I) (X : Finset I) : Prop :=
  let K := peeled E w X
  let x := value w X
  let z := value w (X∪K)ᶜ
  ∃ A B F G, (A∪B)∪(F∪G)=K ∧ Disjoint A B ∧ Disjoint F G ∧ Disjoint (A∪B) (F∪G) ∧
    Independent E A ∧ Independent E B ∧ Independent E F ∧ Independent E G ∧
    connectedOn E (A∪B) ∧ connectedOn E (F∪G) ∧
    (∀ i∈A∪B,∀ j∈F∪G,¬E i j) ∧ value w (F∪G)≤value w (A∪B) ∧
    (∀ i∈A,value w B/2<value w (traceRow E B i)) ∧ (∀ i∈B,value w A/2<value w (traceRow E A i)) ∧
    (∀ i∈F,value w G/2<value w (traceRow E G i)) ∧ (∀ i∈G,value w F/2<value w (traceRow E F i)) ∧
    (∃ u∈A,∃ v∈B,E u v) ∧ (∃ u∈F,∃ v∈G,E u v) ∧
    ∃ t∈K,(∀ i∈K,value w (traceRow E X t)≤value w (traceRow E X i)) ∧
      let δ := x-2*value w (traceRow E X t)
      let h := |value w A-value w B|+|value w F-value w G|
      (1-x-z)*(x+5*δ)/16+(919/2500)*(z+h+δ)/4≤2443/100000

variable {E : I→I→Prop} [DecidableRel E] {w : V I}
theorem at_connected_test (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (degree : ∀ i,row (matrixOf E) w i≤919/2500) {X : Finset I} {loss : ℝ}
    (pass : connectedTest E w X loss) :
    beta (matrixOf E) w≤77/5000+(919/2500)*(loss+11/500)/2 := by
  obtain ⟨A,B,partition,ab,ia,ib,con,l,smallA,smallB,da,db,lo,u,ua,v,vb,uv⟩ := pass
  have xk := (peeled_properties E w X).1
  rw [←partition] at con l lo xk
  have paid := connected_core sy ir tf hw degree ab xk ia ib con smallA smallB da db lo ua vb uv
  dsimp only at paid
  linarith only [paid,l]

theorem at_two_test (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (degree : ∀ i,row (matrixOf E) w i≤919/2500) {X : Finset I}
    (pass : twoTest E w X) : beta (matrixOf E) w≤2443/100000 := by
  obtain ⟨A,B,F,G,partition,ab,fg,comp,ia,ib,if',ig,_,_,sep,order,da,db,df,dg,
    ⟨u,ua,v,vb,uv⟩,_,t,ht,minimum,budget⟩ := pass
  let δ := value w X-2*value w (traceRow E X t)
  have low (i : I) (hi : i∈(A∪B)∪(F∪G)) : (value w X-δ)/2≤value w (traceRow E X i) := by
    have := minimum i (partition ▸ hi)
    dsimp [δ];linarith
  have screen := ((peeled_properties E w X).2 t ht).1
  have x0 : 0≤value w X := sum_nonneg fun i _=>hw.1 i
  have band : 3*δ ≤ value w X := by dsimp [δ];linarith only [screen,x0]
  have xk := (peeled_properties E w X).1
  rw [←partition] at xk
  have paid := two_core sy ir tf hw degree ab fg comp xk ia ib if' ig sep da db df dg low band order ua vb uv
  dsimp only at budget paid
  rw [←partition] at budget
  exact paid.trans budget

theorem regional_bounds (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (_support : ∀ i,0<w i) (_region : strictWedge E w)
    (degree : ∀ i,row (matrixOf E) w i≤919/2500) :
    ((∃ X,orientedMinimum E w X ∧ connectedTest E w X (27/1000)) → beta (matrixOf E) w≤122031/5000000) ∧
    ((∃ X,orientedMinimum E w X ∧ connectedTest E w X (3/1000)) → beta (matrixOf E) w≤3999/200000) ∧
    (((∀ X,orientedMinimum E w X → ¬connectedTest E w X (27/1000)) ∧
      ∃ X,orientedMinimum E w X ∧ twoTest E w X) → beta (matrixOf E) w≤2443/100000) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨X,_,p⟩
    exact (connected_budgets (at_connected_test sy ir tf hw degree p)).1 le_rfl
  · rintro ⟨X,_,p⟩
    exact (connected_budgets (at_connected_test sy ir tf hw degree p)).2 le_rfl
  · rintro ⟨_,X,_,p⟩
    exact at_two_test sy ir tf hw degree p
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.at_connected_test
#print axioms SparseHalfSuite.TraceCut.at_two_test
#print axioms SparseHalfSuite.TraceCut.regional_bounds

