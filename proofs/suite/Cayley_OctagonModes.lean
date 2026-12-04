import Cayley_Weights
open Finset R3Spectral
namespace SparseHalfSuite.Octagon
noncomputable section

def vertex (i : Fin 8) : ℂ :=
  let r := Real.sqrt 2/2
  match i with
  | 0 => ⟨1,0⟩ | 1 => ⟨r,r⟩ | 2 => ⟨0,1⟩ | 3 => ⟨-r,r⟩
  | 4 => ⟨-1,0⟩ | 5 => ⟨-r,-r⟩ | 6 => ⟨0,-1⟩ | _ => ⟨r,-r⟩

def sign8 (i : Fin 8) : ℝ := if i.val<4 then 1 else -1
def low (i : Fin 8) : ℝ := ((vertex i).re+(1+Real.sqrt 2)*(vertex i).im)/2
def high (i : Fin 8) : ℝ := (((vertex i)^3).re+(Real.sqrt 2-1)*((vertex i)^3).im)/2

theorem signs_split (i : Fin 8) : sign8 i=low i+high i := by
  have s2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have s3 : (Real.sqrt 2)^3=2*Real.sqrt 2 := by rw [pow_succ,s2]
  have s4 : (Real.sqrt 2)^4=4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,s2];norm_num
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst i
  all_goals
    norm_num [sign8,low,high,vertex,pow_succ,Complex.mul_re,Complex.mul_im]
    <;> nlinarith only [s2,s3,s4]

theorem sum_eight (f : Fin 8→ℝ) : (∑ i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem sum_halves : (∑ i,sign8 i)=0 ∧
    (∑ i,sign8 i*low i)=2*(2+Real.sqrt 2) ∧ (∑ i,sign8 i*high i)=2*(2-Real.sqrt 2) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have total : (∑ i,sign8 i)=0 := by norm_num [Fin.sum_univ_succ,sign8]
  have first : (∑ i,sign8 i*low i)=2*(2+Real.sqrt 2) := by
    rw [sum_eight];norm_num [sign8,low,vertex]
    nlinarith only [sq]
  have each (i : Fin 8) : sign8 i*low i+sign8 i*high i=1 := by
    rw [←mul_add,←signs_split];unfold sign8;split <;> norm_num
  have comb : (∑ i,sign8 i*low i)+(∑ i,sign8 i*high i)=8 := by
    rw [←sum_add_distrib];simp [each]
  exact ⟨total,first,by linarith⟩

theorem linear_coordinate {I : Type} (N : I→Finset I) (F : I→ℂ) {e : ℝ}
    (mode : ∀ i,(∑ j∈N i,F j)=(e:ℂ)*F i) (a b : ℝ) (i : I) :
    (∑ j∈N i,(a*(F j).re+b*(F j).im)/2)=e*((a*(F i).re+b*(F i).im)/2) := by
  have re := congrArg Complex.re (mode i)
  have im := congrArg Complex.im (mode i)
  simp [Complex.mul_re,Complex.mul_im] at re im
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,←mul_sum,re,im];ring

end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.signs_split
#print axioms SparseHalfSuite.Octagon.sum_eight
#print axioms SparseHalfSuite.Octagon.sum_halves
#print axioms SparseHalfSuite.Octagon.linear_coordinate
