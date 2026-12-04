import Main_ColoredAnchoredHalf
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def rootMenu (lo hi : ℝ) : Fin 4→ℝ×ℝ:=
  ![(0,(1/2)/(1-hi)),(1,(1/2-lo)/(1-lo)),(0,1),(1,1/2)]

theorem menu_capacity {lo hi x : ℝ} (low : 0≤lo) (fromLo : lo≤x) (toHi : x≤hi) (high : hi≤1/2) (j : Fin 4) :
    let a:=(rootMenu lo hi j).1
    let b:=(rootMenu lo hi j).2
    (0≤a ∧ a≤1) ∧ (0≤b ∧ b≤1) ∧ 1/2≤x*a+(1-x)*b := by
  have lp : 0<1-lo:=by linarith
  have hp : 0<1-hi:=by linarith
  have xp : 0≤x:=low.trans fromLo
  fin_cases j
  · change (0≤(0:ℝ) ∧ (0:ℝ)≤1) ∧ (0≤(1/2)/(1-hi) ∧ (1/2)/(1-hi)≤1) ∧ 1/2≤x*0+(1-x)*((1/2)/(1-hi))
    refine ⟨by norm_num,⟨div_nonneg (by norm_num) hp.le,(div_le_one hp).mpr (by linarith)⟩,?_⟩
    rw [mul_zero,zero_add,←mul_div_assoc,le_div_iff₀ hp];linarith
  · change (0≤(1:ℝ) ∧ (1:ℝ)≤1) ∧ (0≤(1/2-lo)/(1-lo) ∧ (1/2-lo)/(1-lo)≤1) ∧ 1/2≤x*1+(1-x)*((1/2-lo)/(1-lo))
    refine ⟨by norm_num,⟨div_nonneg (by linarith) lp.le,(div_le_one lp).mpr (by linarith)⟩,?_⟩
    rw [mul_one,←sub_le_iff_le_add',←mul_div_assoc,le_div_iff₀ lp];nlinarith only [fromLo]
  · change (0≤(0:ℝ) ∧ (0:ℝ)≤1) ∧ (0≤(1:ℝ) ∧ (1:ℝ)≤1) ∧ 1/2≤x*0+(1-x)*1
    refine ⟨by norm_num,by norm_num,?_⟩;linarith
  · change (0≤(1:ℝ) ∧ (1:ℝ)≤1) ∧ (0≤(1/2:ℝ) ∧ (1/2:ℝ)≤1) ∧ 1/2≤x*1+(1-x)*(1/2)
    refine ⟨by norm_num,by norm_num,?_⟩;linarith

theorem rooted_background (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w) (r : I)
    {lo hi : ℝ} (low : 0≤lo) (fromLo : lo≤value w S) (toHi : value w S≤hi) (high : hi≤1/2) (j : Fin 4) :
    let g i:=if E r i then 1 else if i∈S then (rootMenu lo hi j).1 else (rootMenu lo hi j).2
    (∀ i,0≤g i ∧ g i≤1) ∧ 1/2≤average w g := by
  intro g
  let a:=(rootMenu lo hi j).1
  let b:=(rootMenu lo hi j).2
  obtain ⟨ha,hb,hm⟩:=menu_capacity low fromLo toHi high j
  have base (i : I) : (if i∈S then a else b)≤g i:=by
    by_cases hit:E r i <;> by_cases s:i∈S <;> simp [g,hit,s,a,b,ha.2,hb.2]
  have bg (i : I) : w i*(if i∈S then a else b)=a*shore w S i+b*shore w Sᶜ i:=by
    by_cases h:i∈S <;> simp [shore,h] <;> ring
  have size (B : Finset I) : (∑ i,shore w B i)=value w B:=by simp [shore,value]
  have total:=congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
  change (∑ i,(shore w S i+shore w Sᶜ i))=∑ i,w i at total
  rw [sum_add_distrib,size,size,hw.2] at total
  have sum:=(sum_le_sum (s:=univ) fun i _=>mul_le_mul_of_nonneg_left (base i) (hw.1 i))
  simp only [bg,sum_add_distrib,←mul_sum,size] at sum
  refine ⟨fun i=>?_,?_⟩
  · by_cases hit:E r i <;> by_cases h:i∈S <;> simp [g,hit,h,ha,hb]
  · change 1/2≤∑ i,w i*g i
    apply le_trans _ sum
    change 1/2≤a*value w S+b*value w Sᶜ
    rw [show value w Sᶜ=1-value w S by linarith only [total]]
    change 1/2≤value w S*a+(1-value w S)*b at hm
    linarith only [hm]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.menu_capacity
#print axioms SparseHalfSuite.ColoredCuts.rooted_background
