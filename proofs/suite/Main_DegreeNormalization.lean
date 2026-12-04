import Main_WeightedTrace
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {Y : Type} [Fintype Y]

theorem pair_swap (ν : V Y) (F : M Y) : pairSum ν (fun i j=>F j i)=pairSum ν F := by
  unfold pairSum;rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem pair_midpoint (ν : V Y) (F : M Y) : pairSum ν (fun i j=>(F i j+F j i)/2)=pairSum ν F := by
  have eq (e : Y×Y) : ν e.1*ν e.2*((F e.1 e.2+F e.2 e.1)/2)=((ν e.1*ν e.2*F e.1 e.2)+(ν e.1*ν e.2*F e.2 e.1))*2⁻¹ := by ring
  have flip := pair_swap ν F
  unfold pairSum at flip ⊢
  simp_rw [eq];rw [←sum_mul,sum_add_distrib,flip];ring

theorem pair_order (ν : V Y) (non : ∀ i,0≤ν i) {F G : M Y} (bound : ∀ i j,F i j≤G i j) :
    pairSum ν F≤pairSum ν G := sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (bound _ _) (mul_nonneg (non e.1) (non e.2)))

theorem gram_degree_upper (ν g : V Y) (non : ∀ i,0≤ν i) (K : M Y) (sy : symm K) :
    pairSum ν (fun i j=>g i*g j*(K i j)^2)≤pairSum ν (fun i j=>(g i)^2*(K i j)^2) := by
  let F i j := (g i)^2*(K i j)^2
  rw [←pair_midpoint ν F]
  apply pair_order ν non;intro i j;dsimp [F];rw [sy j i]
  nlinarith only [mul_nonneg (sq_nonneg (g i-g j)) (sq_nonneg (K i j))]

theorem normalized_rows (ν : V Y) (prob : capacities ν) (A : M Y) :
    pairSum ν (fun i j=>A i j/row A ν i)≤1 := by
  have top i : (row A ν i)/(row A ν i)≤1 := by by_cases z : row A ν i=0 <;> simp [z]
  have cost i : (∑ j,ν i*ν j*(A i j/row A ν i))=ν i*(row A ν i/row A ν i) := by
    conv_rhs => rw [div_eq_mul_inv,←mul_assoc];arg 1;rw [row,mul_sum]
    rw [sum_mul];apply sum_congr rfl;intro j _;ring
  unfold pairSum;rw [Fintype.sum_prod_type];simp_rw [cost]
  calc _≤∑ i,ν i*1 := sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (top i) (prob.1 i)
       _=1 := by simpa using prob.2

theorem normalized_loss (ν : V Y) (prob : capacities ν) (positive : ∀ i,0<ν i)
    (A : M Y) (sy : symm A) (binary : ∀ i j,A i j=0 ∨ A i j=1)
    (B : Y→Y→Bool) (sub : ∀ i j,B i j=true → A i j=1)
    {D : ℝ} (cap : ∀ i,row A ν i≤D) :
    let d := row A ν
    let Bval (i j : Y) : ℝ := if B i j then 1 else 0
    pairSum ν (fun i j=>Bval i j/(Real.sqrt (d i)*Real.sqrt (d j)))+
      pairSum ν (fun i j=>A i j-Bval i j)/D≤1 := by
  let d := row A ν
  let b (i j : Y) : ℝ := if B i j then 1 else 0
  have a0 i j : 0≤A i j := by rcases binary i j with h|h <;> simp [h]
  have small i j (e : A i j=1) : 0<d i := by
    have le := single_le_sum (s:=univ) (f:=fun k=>A i k*ν k) (fun k _=>mul_nonneg (a0 i k) (prob.1 k)) (mem_univ j)
    change A i j*ν j≤d i at le;rw [e,one_mul] at le;exact (positive j).trans_le le
  let F i j := A i j/d i
  have line i j : b i j/(Real.sqrt (d i)*Real.sqrt (d j))+(A i j-b i j)/D≤(F i j+F j i)/2 := by
    dsimp [F];rw [sy j i]
    rcases binary i j with e|e
    · have off : B i j≠true := fun h=>by linarith only [e,sub i j h]
      simp [b,off,e]
    · have di := small i j e
      have dj := small j i ((sy j i).trans e)
      rw [e]
      by_cases marked : B i j=true
      · simp only [b,marked,if_true,sub_self,zero_div,add_zero]
        have vi : (Real.sqrt (d i))⁻¹^2=(d i)⁻¹ := by rw [inv_pow,Real.sq_sqrt di.le]
        have vj : (Real.sqrt (d j))⁻¹^2=(d j)⁻¹ := by rw [inv_pow,Real.sq_sqrt dj.le]
        have sq := sq_nonneg ((Real.sqrt (d i))⁻¹-(Real.sqrt (d j))⁻¹)
        simp only [one_div,mul_inv_rev]
        rw [←vi,←vj]
        linarith only [sq]
      · simp [b,marked]
        have u := one_div_le_one_div_of_le di (cap i)
        have v := one_div_le_one_div_of_le dj (cap j)
        simp only [one_div] at u v;linarith only [u,v]
  have bound := pair_order ν prob.1 line
  rw [pair_midpoint] at bound
  have endpt := normalized_rows ν prob A
  change _≤pairSum ν F at bound;change pairSum ν F≤1 at endpt
  change pairSum ν _+pairSum ν _/D≤1
  apply le_trans _ (bound.trans endpt)
  apply le_of_eq;unfold pairSum;simp only [mul_add,sum_add_distrib,div_eq_mul_inv,←mul_assoc,←sum_mul];rfl
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pair_swap
#print axioms SparseHalfSuite.Cuts.pair_midpoint
#print axioms SparseHalfSuite.Cuts.pair_order
#print axioms SparseHalfSuite.Cuts.gram_degree_upper
#print axioms SparseHalfSuite.Cuts.normalized_rows
#print axioms SparseHalfSuite.Cuts.normalized_loss
