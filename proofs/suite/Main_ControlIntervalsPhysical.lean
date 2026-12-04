import Main_ControlIntervalsGram
import Main_ControlIntervalsData

open Finset R3Spectral
namespace SparseHalfSuite.ControlIntervals
noncomputable section
variable {n : Nat}
def matrix (d : Book n) : M (Fin n) := fun i j=>(A d i j:ℝ)
def amounts (v : Fin n→Int) (den : Int) : V (Fin n) := fun i=>(v i:ℝ)/(den:ℝ)
def factors (d : Book n) (i k : Fin n) : ℝ := (hv d i k:ℝ)/(d.S:ℝ)

theorem ratioSum (v : Fin n→Int) (den : ℝ) :
    (∑ i,(v i:ℝ)/den)=((∑ i,v i:Int):ℝ)/den := by
  simp [div_eq_mul_inv,Finset.sum_mul]

theorem row_ratio (d : Book n) (v : Fin n→Int) (den : Int) (i : Fin n) :
    row (matrix d) (amounts v den) i=((∑ j,A d i j*v j:Int):ℝ)/(den:ℝ) := by
  simp [row,matrix,amounts,div_eq_mul_inv,←mul_assoc,Finset.sum_mul]

theorem form_ratio (d : Book n) (v p : Fin n→Int) (den : Int)
    (price : ∀ i,(∑ j,A d i j*v j)=p i) :
    form (matrix d) (amounts v den) (amounts v den)=((∑ i,v i*p i:Int):ℝ)/(den:ℝ)^2 := by
  unfold form
  simp_rw [row_ratio,price,amounts]
  calc
    _ = ∑ i,((v i*p i:Int):ℝ)/(den:ℝ)^2 := by
      apply sum_congr rfl;intro i _;push_cast;ring
    _ = _ := ratioSum _ _

theorem error_ratio {d : Book n} (r : Rows d) (room : n*(d.lim*d.lim)<radix)
    (hn : 0<(d.N:ℝ)) (hs : 0<(d.S:ℝ)) :
    (∑ i,∑ j,|amounts d.u d.N i*matrix d i j*amounts d.u d.N j/2-product (factors d) i j|)=
    ((∑ i,d.errs i:Int):ℝ)/(2*(d.N:ℝ)^2*(d.S:ℝ)^2) := by
  have g i j : product (factors d) i j=((actualGram d i j:Int):ℝ)/(d.S:ℝ)^2 := by
    unfold product factors actualGram
    rw [←ratioSum]
    apply sum_congr rfl;intro k _;push_cast;ring
  have h i j : amounts d.u d.N i*matrix d i j*amounts d.u d.N j/2-product (factors d) i j=
      (realErr d i j:ℝ)/(2*(d.N:ℝ)^2*(d.S:ℝ)^2) := by
    rw [g];unfold amounts matrix realErr Cnum;push_cast
    field_simp;ring
  have positive : 0<2*(d.N:ℝ)^2*(d.S:ℝ)^2 := by positivity
  simp_rw [h,abs_div,abs_of_pos positive,←Int.cast_abs,ratioSum,err_row r room]

theorem interval {d : Book n} (r : Rows d) (header : totalTest d=true) :
    let a:=matrix d
    let w:=amounts d.u d.N
    let f:=amounts d.f d.D
    f∈halves w ∧ energy a f=(d.high:ℝ) ∧ (d.low:ℝ)≤beta a w ∧ beta a w≤(d.high:ℝ) := by
  simp only [totalTest,decide_eq_true_eq,tally_sum] at header
  obtain ⟨pn,pd,ps,room,mass,half,lower,upper⟩:=header
  have Np : 0<(d.N:ℝ):=by exact_mod_cast pn
  have Dp : 0<(d.D:ℝ):=by exact_mod_cast pd
  have Sp : 0<(d.S:ℝ):=by exact_mod_cast ps
  have rd i := (row_facts r i).2.2.2.2.2.2.2.1
  have pf i := (row_facts r i).2.2.2.2.2.2.2.2.1
  have unit : capacities (amounts d.u d.N) := by
    refine ⟨fun i=>div_nonneg (by exact_mod_cast (row_facts r i).1.le) Np.le,?_⟩
    unfold amounts
    rw [ratioSum,mass,div_self (ne_of_gt Np)]
  have feasible : amounts d.f d.D∈halves (amounts d.u d.N) := by
    refine ⟨fun i=>⟨div_nonneg (by exact_mod_cast (row_facts r i).2.1) Dp.le,?_⟩,?_⟩
    · change (d.f i:ℝ)/d.D≤(d.u i:ℝ)/d.N
      apply (div_le_div_iff₀ Dp Np).mpr
      exact_mod_cast (row_facts r i).2.2.1
    · unfold amounts;rw [ratioSum]
      have h : (2:ℝ)*((∑ i,d.f i:Int):ℝ)=d.D := by exact_mod_cast half
      push_cast at h
      field_simp;linarith
  have hFee := congrArg (fun q:ℚ=>(q:ℝ)) upper
  push_cast at hFee
  have fee : energy (matrix d) (amounts d.f d.D)=(d.high:ℝ) := by
    unfold energy R4Rounding.cost
    rw [form_ratio d d.f d.price d.D pf,←hFee];push_cast;ring
  have sym : symm (matrix d) := by
    intro i j
    simp only [matrix,A,(row_facts r i).2.2.2.2.1 j]
  have diag i : matrix d i i=0 := by simp [matrix,A,(row_facts r i).2.2.2.1]
  have nn i j : 0≤matrix d i j := by unfold matrix A;split <;> norm_num
  have floor:=physical_floor sym diag nn unit ((d.med:ℝ)/(d.N:ℝ)) (factors d)
  have deviation :
      (∑ i,amounts d.u d.N i * |row (matrix d) (amounts d.u d.N) i-(d.med:ℝ)/(d.N:ℝ)|)=
      ((∑ i,d.u i*|d.dg i-d.med|:Int):ℝ)/(d.N:ℝ)^2 := by
    rw [←ratioSum]
    apply sum_congr rfl
    intro i _
    rw [row_ratio,rd,←sub_div,abs_div,abs_of_pos Np]
    unfold amounts;push_cast;ring
  rw [form_ratio d d.u d.dg d.N rd,error_ratio r room Np Sp,deviation] at floor
  have hLow:=congrArg (fun q:ℚ=>(q:ℝ)) lower
  push_cast at hLow
  refine ⟨feasible,fee,?_,fee ▸ beta_le unit feasible⟩
  rw [←hLow]
  apply le_trans _ floor
  push_cast
  apply le_of_eq
  field_simp;ring

end
end SparseHalfSuite.ControlIntervals
#print axioms SparseHalfSuite.ControlIntervals.ratioSum
#print axioms SparseHalfSuite.ControlIntervals.row_ratio
#print axioms SparseHalfSuite.ControlIntervals.form_ratio
#print axioms SparseHalfSuite.ControlIntervals.error_ratio
#print axioms SparseHalfSuite.ControlIntervals.interval
