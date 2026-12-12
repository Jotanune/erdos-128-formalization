import Rigidity_HexagonCore
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

omit [DecidableEq I] in
theorem field_budget {φ : I→Fin 9} (w : V I) (wn : ∀ i,0≤w i) (x : I) (k : Fin 9) :
    fibreField E φ w x k≤push φ w k := by
  rw [←fibre_total];apply sum_le_sum;intro y _;split_ifs <;> first | exact wn _ | rfl

omit [DecidableEq I] in
theorem adjacent_fields (sy : Symmetric E) (tf : TriangleFree E) {φ : I→Fin 9} (w : V I) (wn : ∀ i,0≤w i)
    {x y : I} (edge : E x y) (k : Fin 9) :
    fibreField E φ w x k+fibreField E φ w y k≤push φ w k := by
  rw [←fibre_total];unfold fibreField;rw [←sum_add_distrib]
  apply sum_le_sum;intro j _
  have no : ¬(E x j.val ∧ E y j.val):=fun h=>tf x y j.val edge h.2 (sy h.1)
  by_cases hx : E x j.val <;> by_cases hy : E y j.val <;> simp [hx,hy,wn] at no ⊢

theorem rotation : ∀ k : Fin 3,(k+1)+1=k+2 ∧ (k+1)+2=k ∧ (k+2)+1=k ∧ (k+2)+2=k+1 := by decide +kernel

theorem edge_budget (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ x,0<w x) (reg : ∀ x,row (matrixOf E) w x=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k))
    (r : Fin 3→ℝ) (constant : ∀ k,∀ x : Fibre φ (core k),missMass E φ w k x.val=r k) (k : Fin 3) :
    let b j:=push φ w (core j)
    r (k+1)+r (k+2)≤b (k+1)+b (k+2)-b k := by
  intro b
  obtain ⟨x,y,edge⟩:=core_pair_edge sy tf m w law pos reg high k (z k)
  have a:=core_degree m w law reg high (k+1) x
  have c:=core_degree m w law reg high (k+2) y
  rw [constant] at a c
  obtain ⟨h₁,h₂,h₃,h₄⟩:=rotation k
  unfold coreDegree at a c;rw [h₁,h₂] at a;rw [h₃,h₄] at c
  have xx:=field_budget (E:=E) (φ:=φ) w law.1 x.val (core (k+2))
  have yy:=field_budget (E:=E) (φ:=φ) w law.1 y.val (core (k+1))
  have dis:=adjacent_fields sy tf (φ:=φ) w law.1 edge (core k)
  dsimp only [b];linarith only [a,c,xx,yy,dis,cyclic_mass (push φ w) k]

/-- At three nonempty opposite edges the three sets of core vertices must
all have the same weight. Every core degree is then exactly half of the
total core mass. -/
theorem balanced_triple (b r : Fin 3→ℝ) (lower : ∀ k,b k/2≤r k)
    (pair : ∀ k,r (k+1)+r (k+2)≤b (k+1)+b (k+2)-b k) :
    ∀ k,r k=b k/2 ∧ b k=(b 0+b 1+b 2)/3 := by
  have p:=pair 0;have q:=pair 1;have u:=pair 2
  change r 1+r 2≤b 1+b 2-b 0 at p;change r 2+r 0≤b 2+b 0-b 1 at q;change r 0+r 1≤b 0+b 1-b 2 at u
  intro k;fin_cases k
  · change r 0=b 0/2 ∧ b 0=(b 0+b 1+b 2)/3
    constructor <;> linarith only [p,q,u,lower 0,lower 1,lower 2]
  · change r 1=b 1/2 ∧ b 1=(b 0+b 1+b 2)/3
    constructor <;> linarith only [p,q,u,lower 0,lower 1,lower 2]
  · change r 2=b 2/2 ∧ b 2=(b 0+b 1+b 2)/3
    constructor <;> linarith only [p,q,u,lower 0,lower 1,lower 2]
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.field_budget
#print axioms SparseHalfSuite.Graphon.Hexagon.adjacent_fields
#print axioms SparseHalfSuite.Graphon.Hexagon.rotation
#print axioms SparseHalfSuite.Graphon.Hexagon.edge_budget
#print axioms SparseHalfSuite.Graphon.Hexagon.balanced_triple

