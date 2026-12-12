import ThirdHexSingle
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


def label : Fin 3→Fin 9→Fin 9 :=
  ![![0,1,2,3,4,5,6,7,8],![5,0,1,2,3,4,8,6,7],![4,5,0,1,2,3,7,8,6]]
def available : Fin 9→Finset (Fin 9) :=
  ![{1,3,5,6},{0,2,7},{1,3,8},{0,2,4,6},{3,5,7},{0,4,8},{0,3,7,8},{1,4,6,8},{2,5,6,7}]
def overlay (i j : Fin 9) : ℝ := if j∈available i then 1 else 0
theorem injective : ∀ k i j,label k i=label k j→i=j:=by decide +kernel
theorem order : ∀ k, label k (first k)=0 ∧ label k (core k)=6 ∧
    (∀ i, i=1 ∨ i=4 → ∃ b,label k (side (k+1) b)=i) ∧
    (∀ i, i=2 ∨ i=5 → ∃ b,label k (side (k+2) b)=i):=by decide +kernel

theorem excluded : ∀ k i j, Disjoint (patterns i) (patterns j) →
    label k j∉available (label k i) →
    ∃ l,l≠k ∧ ((i=first l ∧ j=last l) ∨ (i=last l ∧ j=first l)):=by decide +kernel

def hand (x y z r : ℝ) : V (Fin 9):=![x,y,z,0,y,z,r,0,0]
theorem sum9 (f : V (Fin 9)) :
    (∑ i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+f 8))))))) := by
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  rfl
theorem charge (x y z r : ℝ) (f : V (Fin 9)) :
    (∑ i,hand x y z r i*f i)=x*f 0+y*(f 1+f 4)+z*(f 2+f 5)+r*f 6 := by
  rw [sum9]
  change x*f 0+(y*f 1+(z*f 2+(0*f 3+(y*f 4+(z*f 5+(r*f 6+(0*f 7+0*f 8)))))))=_
  ring
theorem cost (x y z r : ℝ) : energy overlay (hand x y z r)=2*y*z+x*(y+z+r) := by
  have v (i : Fin 9) : row overlay (hand x y z r) i=
      x*overlay i 0+y*(overlay i 1+overlay i 4)+z*(overlay i 2+overlay i 5)+r*overlay i 6 := by
    unfold row
    simp_rw [mul_comm (overlay i _)]
    exact charge _ _ _ _ (overlay i)
  unfold energy R4Rounding.cost form
  rw [charge]
  simp only [v]
  change (x*(x*0+y*(1+0)+z*(0+1)+r*1)+
    y*((x*1+y*(0+0)+z*(1+0)+r*0)+(x*0+y*(0+0)+z*(0+1)+r*0))+
    z*((x*0+y*(1+0)+z*(0+0)+r*0)+(x*1+y*(0+1)+z*(0+0)+r*0))+
    r*(x*1+y*(0+0)+z*(0+0)+r*0))/2=_
  ring

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.injective
#print axioms SparseHalfSuite.Graphon.Third.Six.order
#print axioms SparseHalfSuite.Graphon.Third.Six.excluded
#print axioms SparseHalfSuite.Graphon.Third.Six.charge
#print axioms SparseHalfSuite.Graphon.Third.Six.cost
