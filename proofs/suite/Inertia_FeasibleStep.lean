import Inertia_SmallSteps
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]

def perturbed (w v : V I) (t : ℝ) (i : I):=w i+t*v i

theorem interior_steps {A : M I} {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) (v : V I) (tangent : ∑ i,v i=0) :
    ArbitrarilySmall (fun t=>capacities (perturbed w v t) ∧ (∀ i,0<perturbed w v t i) ∧
      beta A (perturbed w v t)≤beta A w) := by
  classical
  obtain ⟨dist,pos,localMax⟩:=maximum
  obtain ⟨i,_,least⟩:=univ.exists_min_image w univ_nonempty
  let cap:=1+∑ j,|v j|
  have cp : 0<cap:=by dsimp only [cap];positivity
  have bound j : |v j|≤cap := by
    have q:=single_le_sum (f:=fun i=>|v i|) (fun u _=>abs_nonneg (v u)) (mem_univ j)
    dsimp only [cap];linarith
  intro ε eps
  let t:=min (ε/2) ((min dist (w i))/(2*cap))
  have small : 0<t:=lt_min (half_pos eps) (div_pos (lt_min pos (positive i)) (by linarith))
  have step : 0<t*cap:=mul_pos small cp
  have two : t*(2*cap)≤min dist (w i):=(le_div_iff₀ (by linarith : 0<2*cap)).mp (min_le_right _ _)
  have size j : |t*v j|<min dist (w i) := by
    rw [abs_mul,abs_of_pos small]
    linarith only [mul_le_mul_of_nonneg_left (bound j) small.le,two,step]
  have site j : 0<perturbed w v t j := by
    have l:=neg_abs_le (t*v j);have h:=(size j).trans_le (min_le_right _ _)
    change 0<w j+t*v j;linarith only [least j (mem_univ _),l,h]
  have law : capacities (perturbed w v t):=⟨fun j=>(site j).le,by simp [perturbed,sum_add_distrib,←mul_sum,hw.2,tangent]⟩
  refine ⟨t,small,(min_le_left _ _).trans_lt (by linarith : ε/2<ε),law,site,localMax _ law ?_⟩
  intro j
  simpa only [perturbed,add_sub_cancel_left] using (size j).trans_le (min_le_left _ _)
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.interior_steps
