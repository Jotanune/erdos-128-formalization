import Finite_Half_Check
import Mathlib.Data.Complex.Basic
namespace SparseHalfSuite.FiniteCheck.Quaternion
noncomputable section
/-- Action on column vectors of the two matrices printed in the article. -/
def Iop (v : ℂ × ℂ) := (Complex.I*v.1,-Complex.I*v.2)
def Jop (v : ℂ × ℂ) := (v.2,-v.1)
def minus (v : ℂ × ℂ) := (-v.1,-v.2)
theorem relations (v : ℂ × ℂ) : Iop (Iop v)=minus v ∧ Jop (Jop v)=minus v ∧
    Jop (Iop v)=minus (Iop (Jop v)) := by
  obtain ⟨x,y⟩ := v
  simp [Iop,Jop,minus,←mul_assoc,Complex.I_mul_I]

/-- Code i^a j^b by a+4b, 0≤a<4, 0≤b<2. The central minus one adds two to a. -/
def centralMinus (u : Fin 8) : Fin 8 := ⟨(u.val/4*4+(u.val+2)%4)%8,Nat.mod_lt _ (by decide)⟩
def adjacent (u v : Fin 8) : Bool := centralMinus u == v
def witness (i : Fin 8) : Nat := if i.val%4<2 then 2 else 0
theorem matching : (∀ i,centralMinus (centralMinus i)=i ∧ centralMinus i≠i) ∧
    (∀ i j, adjacent i j = adjacent j i) := by decide
theorem occupied : (∀ i,witness i≤2) ∧ (∑ i,witness i)=8 ∧ bill adjacent witness=0 := by decide
theorem exact_half : beta (realMatrix adjacent) (Regular.uniform (Fin 8))=0 := by
  obtain ⟨r,hr,em,_⟩ := optimum (realMatrix adjacent) (Regular.uniform_capacity (ι:=Fin 8))
  have pos := energy_mono (A:=realMatrix adjacent)
    (fun i j=>by dsimp [realMatrix];split <;> norm_num) (f:=fun _=>0)
    (fun _=>le_rfl) (fun i=>(hr.1 i).1)
  have lower : 0≤beta (realMatrix adjacent) (Regular.uniform (Fin 8)) := by
    rw [←em]
    simpa [energy,R4Rounding.cost,R3Spectral.form,R3Spectral.row] using pos
  have up := certified_upper adjacent witness occupied.1 occupied.2.1
  rw [occupied.2.2] at up
  simpa using le_antisymm (by simpa using up) lower
end
end SparseHalfSuite.FiniteCheck.Quaternion
#print axioms SparseHalfSuite.FiniteCheck.Quaternion.relations
#print axioms SparseHalfSuite.FiniteCheck.Quaternion.matching
#print axioms SparseHalfSuite.FiniteCheck.Quaternion.occupied
#print axioms SparseHalfSuite.FiniteCheck.Quaternion.exact_half
