import Rigidity_VegaProjection
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {K : Type} [Fintype K]

abbrev Sites (K : Type) := K ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Fin 2))
def profile (u : V K) (P Q : V (Fin 3)) (x y : ℝ) : V (Sites K) :=
  Sum.elim u (Sum.elim P (Sum.elim Q ![x,y]))

def matrix (A : M K) (zone : K→Fin 3) : M (Sites K) :=
  fun i j=>match i,j with
  | .inl k,.inl l => A k l
  | .inl k,.inr (.inl h) | .inr (.inl h),.inl k |
    .inl k,.inr (.inr (.inl h)) | .inr (.inr (.inl h)),.inl k => if zone k=h then 1 else 0
  | .inr (.inl h),.inr (.inr (.inl l)) | .inr (.inr (.inl l)),.inr (.inl h) => if h=l then 0 else 1
  | .inr (.inl _),.inr (.inr (.inr b)) | .inr (.inr (.inr b)),.inr (.inl _) => if b=0 then 1 else 0
  | .inr (.inr (.inl _)),.inr (.inr (.inr b)) | .inr (.inr (.inr b)),.inr (.inr (.inl _)) => if b=1 then 1 else 0
  | .inr (.inr (.inr b)),.inr (.inr (.inr c)) => if b=c then 0 else 1
  | _,_ => 0

def zonal (zone : K→Fin 3) (u : V K) (i : Fin 3) := ∑ k,if zone k=i then u k else 0

theorem zone_integral (zone : K→Fin 3) (u : V K) (h : Fin 3→ℝ) :
    (∑ i,zonal zone u i*h i)=∑ k,u k*h (zone k) := by
  classical
  unfold zonal;simp_rw [sum_mul];rw [sum_comm]
  apply sum_congr rfl;intro k _
  simp [ite_mul]

theorem zone_mass (zone : K→Fin 3) (u : V K) : (∑ i,zonal zone u i)=∑ k,u k := by
  simpa using zone_integral zone u (fun _=>1)

theorem profile_mass (u : V K) (P Q : V (Fin 3)) (x y : ℝ) :
    (∑ i,profile u P Q x y i)=(∑ k,u k)+(∑ i,P i)+(∑ i,Q i)+x+y := by
  simp [profile,Fintype.sum_sum_type,Fin.sum_univ_two];ring

theorem row_core (A : M K) (zone : K→Fin 3) (u : V K) (P Q : V (Fin 3)) (x y : ℝ) (k : K) :
    row (matrix A zone) (profile u P Q x y) (.inl k)=row A u k+P (zone k)+Q (zone k) := by
  simp [row,profile,matrix,Fintype.sum_sum_type,Fin.sum_univ_two,ite_mul,add_assoc]

theorem row_outer (A : M K) (zone : K→Fin 3) (u : V K) (P Q : V (Fin 3)) (x y : ℝ) (i : Fin 3) :
    row (matrix A zone) (profile u P Q x y) (.inr (.inl i))=zonal zone u i+(∑ j,Q j)-Q i+x ∧
    row (matrix A zone) (profile u P Q x y) (.inr (.inr (.inl i)))=zonal zone u i+(∑ j,P j)-P i+y := by
  fin_cases i <;> constructor <;> simp [row,profile,matrix,zonal,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_three,ite_mul] <;> ring

theorem row_centres (A : M K) (zone : K→Fin 3) (u : V K) (P Q : V (Fin 3)) (x y : ℝ) :
    row (matrix A zone) (profile u P Q x y) (.inr (.inr (.inr 0)))=(∑ i,P i)+y ∧
    row (matrix A zone) (profile u P Q x y) (.inr (.inr (.inr 1)))=(∑ i,Q i)+x := by
  simp [row,profile,matrix,Fintype.sum_sum_type,Fin.sum_univ_two]

end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.zone_integral
#print axioms SparseHalfSuite.Graphon.Vega.zone_mass
#print axioms SparseHalfSuite.Graphon.Vega.profile_mass
#print axioms SparseHalfSuite.Graphon.Vega.row_core
#print axioms SparseHalfSuite.Graphon.Vega.row_outer
#print axioms SparseHalfSuite.Graphon.Vega.row_centres
