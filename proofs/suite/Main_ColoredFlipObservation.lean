import Main_ColoredCoreBill
import Main_ColoredFlip
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem triple_four_expectation (w : V I) (hw : capacities w) (a b : I→I→ℝ) :
    average (sample w 4) (fun u=>a (u 0) (u 2)*b (u 0) (u 1))=
    average w (fun p=>average w (a p)*average w (b p)) := by
  let F (z : Fin 6→I):=a (z 0) (z 3)*b (z 0) (z 1)*1
  let G (u : Fin 4→I):=a (u 0) (u 2)*b (u 0) (u 1)
  let s:=Equiv.swap (2:Fin 6) 3
  have eq (z : Fin 6→I):F (z ∘ s)=G (dropSite (dropSite z)):=by
    change a (z 0) (z 2)*b (z 0) (z 1)*1=_;exact mul_one _
  have law:=expectation_permutation w s F
  simp_rw [eq] at law
  rw [drop_last_draw w hw 5 (fun u=>G (dropSite u)),drop_last_draw w hw] at law
  rw [show (fun u : Fin 4→I=>a (u 0) (u 2)*b (u 0) (u 1))=G from rfl,law]
  have pay:=root_pair_integration w hw a b (fun _ _=>1)
  simpa only [F,avg_constant w hw,mul_one] using pay

def refFlip (A : M I) (U V H : Finset I) (edge : Bool) (z : Fin 4→I) :=
  (if z 2∈H ∧ decide (A (z 0) (z 2)=1)=edge then (1:ℝ) else 0) *
    (memberPay U (z 0)*(A (z 0) (z 1)*(memberPay V (z 1)-memberPay U (z 1))))

theorem sampled_flip (A : M I) (w : V I) (hw : capacities w) (U V H : Finset I) (edge : Bool)
    (budget : ∀ L : I→ℝ,(∀ i,0≤L i) →
      0≤∑ i,L i*(shore w U i*(row A (shore w V) i-row A (shore w U) i))) :
    0≤average (sample w 4) (refFlip A U V H edge) := by
  let a i j : ℝ:=if j∈H ∧ decide (A i j=1)=edge then 1 else 0
  let b i j:=memberPay U i*(A i j*(memberPay V j-memberPay U j))
  change 0≤average (sample w 4) (fun z=>a (z 0) (z 2)*b (z 0) (z 1))
  rw [triple_four_expectation w hw]
  have kernel (F : Finset I) (i : I) : average w (fun j=>A i j*memberPay F j)=row A (shore w F) i := by
    apply sum_congr rfl;intro j _
    by_cases h:j∈F <;> simp [memberPay,shore,h,mul_comm]
  have inner (i : I) : average w (b i)=memberPay U i*(row A (shore w V) i-row A (shore w U) i):=by
    have e : b i=(fun j=>memberPay U i*((fun k=>A i k*memberPay V k)-(fun k=>A i k*memberPay U k)) j):=by
      funext j;dsimp only [b,Pi.sub_apply];ring
    rw [e,avg_scale,map_sub,kernel,kernel]
  have pos (i : I) : 0≤average w (a i):=sum_nonneg fun j _=>mul_nonneg (hw.1 j) (by unfold a;split <;> norm_num)
  apply (budget _ pos).trans_eq
  apply sum_congr rfl;intro i _
  change _=w i*(average w (a i)*average w (b i))
  rw [inner]
  by_cases h : i∈U <;> simp [memberPay,shore,h,mul_comm,mul_left_comm,mul_assoc]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.triple_four_expectation
#print axioms SparseHalfSuite.ColoredCuts.sampled_flip
