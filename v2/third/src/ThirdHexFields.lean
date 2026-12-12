import ThirdObstruction
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


structure Ground (E : I→I→Prop) [DecidableRel E] (w : V I) (t : Fin 6→I) (φ : I→Fin 9) :
    Prop where
  sy : Symmetric E
  ir : Irreflexive E
  tf : TriangleFree E
  maxi : MaximalTF E
  atlas : Classes E t φ
  hubs : ∀ i, ∃ z, φ z=core i
  fixed : ∀ i, RealEdge E φ i → ∀ z z' x,φ z=core i → φ z'=core i →
    (φ x=core (i+1) ∨ φ x=core (i+2)) → (E z x ↔ E z' x)
  law : capacities w
  pos : ∀ x,0<w x
  low : ∀ x,1/3≤row (matrixOf E) w x

def hub (φ : I→Fin 9) (w : V I) (k : Fin 3) := push φ w (core k)
def wing (φ : I→Fin 9) (w : V I) (k : Fin 3) := push φ w (first k)
def gap (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (k : Fin 3) (z : I) :=
  hub φ w (k+1)+hub φ w (k+2)-coreDegree E φ w k z

section
variable {K : Type} [DecidableEq K] {δ : I→K}

theorem field_nonneg (law : capacities w) (x : I) (k : K) :
    0≤fibreField E δ w x k := by
  apply sum_nonneg
  intro i _
  split
  · exact law.1 _
  · exact le_rfl

theorem field_cap (law : capacities w) (x : I) (k : K) :
    fibreField E δ w x k≤push δ w k := by
  rw [←fibre_total]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact law.1 _

theorem field_gap (pos : ∀ x,0<w x) {x y : I} (off : ¬ E x y) :
    fibreField E δ w x (δ y)<push δ w (δ y) := by
  rw [←fibre_total]
  apply sum_lt_sum
  · intro i _
    split
    · exact le_rfl
    · exact (pos _).le
  · refine ⟨⟨y,rfl⟩,mem_univ _,?_⟩
    exact (if_neg off).trans_lt (pos _)

theorem anti (sy : Symmetric E) (tf : TriangleFree E) (law : capacities w)
    {x y : I} (adj : E x y) (k : K) :
    fibreField E δ w x k+fibreField E δ w y k≤push δ w k := by
  rw [←fibre_total]
  unfold fibreField
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases a : E x z.val
  · rw [if_pos a,if_neg (fun b=>tf x y z.val adj b (sy a)),add_zero]
  · rw [if_neg a,zero_add]
    split
    · exact le_rfl
    · exact law.1 _
end

namespace Ground
variable (h : Ground E w t φ)
include h

theorem exact_degree (i : Fin 6) : row (matrixOf E) w (t i)=1/3 := by
  apply (saturated_list (E:=E) w h.law h.pos h.low
    (by decide : Fintype.card (Fin 6)=3*2) t _).2
  intro x
  have r : univ.filter (fun j=>E (t j) x)=patterns (φ x):=by
    ext j
    simp [h.atlas.trace]
  rw [r]
  exact (by decide +kernel : ∀ j,(patterns j).card≤2) (φ x)

theorem triples (i : Fin 6) : value (push φ w) (rings i)=1/3 := by
  rw [←rings_exact,integral_classes,←h.exact_degree i]
  unfold value row matrixOf
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  simp [cycleStar,h.atlas.trace]

theorem masses (k : Fin 3) :
    push φ w (first k)=hub φ w k+shift (push φ w) ∧
    push φ w (last k)=hub φ w k+shift (push φ w) := by
  let p:=push φ w
  have a : value p {1,5,6}=1/3:=h.triples 0
  have b : value p {0,2,7}=1/3:=h.triples 1
  have c : value p {1,3,8}=1/3:=h.triples 2
  have d : value p {2,4,6}=1/3:=h.triples 3
  have e : value p {3,5,7}=1/3:=h.triples 4
  have f : value p {0,4,8}=1/3:=h.triples 5
  simp (disch := decide) only [value,sum_insert,sum_singleton] at a b c d e f
  fin_cases k
  · change p 0=p 6+shift p ∧ p 3=p 6+shift p
    unfold shift totalCore
    constructor <;> linarith only [a,b,c,d,e,f]
  · change p 1=p 7+shift p ∧ p 4=p 7+shift p
    unfold shift totalCore
    constructor <;> linarith only [a,b,c,d,e,f]
  · change p 2=p 8+shift p ∧ p 5=p 8+shift p
    unfold shift totalCore
    constructor <;> linarith only [a,b,c,d,e,f]

theorem pair_mass (k : Fin 3) (b : Bool) : push φ w (side k b)=wing φ w k:=by
  cases b
  · rfl
  · exact (h.masses k).2.trans (h.masses k).1.symm

theorem split (k : Fin 3) :
    2*wing φ w k=1/3+hub φ w k-hub φ w (k+1)-hub φ w (k+2) := by
  unfold wing hub
  rw [(h.masses k).1]
  unfold hub shift
  linarith only [cyclic_mass (push φ w) k]
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.field_nonneg
#print axioms SparseHalfSuite.Graphon.Third.Six.field_cap
#print axioms SparseHalfSuite.Graphon.Third.Six.field_gap
#print axioms SparseHalfSuite.Graphon.Third.Six.anti
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.exact_degree
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.triples
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.masses
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.pair_mass
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.split
