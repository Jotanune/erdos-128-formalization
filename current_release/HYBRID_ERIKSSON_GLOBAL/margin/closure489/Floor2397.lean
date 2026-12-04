import AllCutFloor
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction
noncomputable section
private theorem dencap {x j:ℝ} (_lo:1/3≤x) (up:x<1/2) (jc:j≤(1996249/50000000 : ℝ)) (je:j≤(1996249/50000000 : ℝ)+cutEnvelope x-(2397/100000 : ℝ)) :
    j≤(101/1000 : ℝ)*(1-x)^2 := by
  by_cases left:x≤(371/1000 : ℝ)
  · nlinarith only [jc,mul_nonneg (sub_nonneg.mpr left) (show 0≤2-x-(371/1000 : ℝ) by linarith)]
  by_cases mid:x≤3/8
  · rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope] at je
    have cp : 0≤(x-(371/1000 : ℝ))*((3/8 : ℝ)-x) := mul_nonneg (by linarith only [left]) (by linarith only [mid])
    have local_id : ((43261/1000000000 : ℝ)*((3/8 : ℝ)-x)^2+2*(12629/200000000 : ℝ)*(x-(371/1000 : ℝ))*((3/8 : ℝ)-x)+(12129/200000000 : ℝ)*(x-(371/1000 : ℝ))^2) = ((3/8 : ℝ)-(371/1000 : ℝ))^2*((101/1000 : ℝ)*(1-x)^2-(1996249/50000000 : ℝ)-(3*x^2/2-5*x/4+9/32)+(2397/100000 : ℝ)) := by ring
    nlinarith only [je,local_id,cp,sq_nonneg ((3/8 : ℝ)-x),sq_nonneg (x-(371/1000 : ℝ))]
  · rw [cutEnvelope,if_neg mid] at je
    nlinarith only [je,sq_nonneg (2*(601/1000 : ℝ)*x-(2*(101/1000 : ℝ)+1/4))]
private theorem prcap {x:ℝ} (lo:1/3≤x) (_up:x<1/2) : x*((1996249/50000000 : ℝ)+cutEnvelope x)<(2397/100000 : ℝ) := by
  by_cases mid:x≤3/8
  · rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope]
    have slack:=mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr mid))
      (show 0≤3/2*(x+1/3+3/8)-5/4 by linarith)
    nlinarith only [slack,mid,lo]
  · rw [cutEnvelope,if_neg mid]
    have square:=sq_nonneg ((27/40)*(x-2/5)+(1/25-(1996249/50000000 : ℝ)))
    have rem:=mul_nonneg (show 0≤x-3/8 by linarith only [mid]) (sq_nonneg (x-2/5))
    nlinarith only [square,rem]
theorem cut_floor_2397 {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (sy:Symmetric E) (ir:Irreflexive E) (tf:TriangleFree E) {w:V I} (hw:capacities w)
    (bad:(2397/100000 : ℝ)≤beta (matrixOf E) w) (Z:Finset I) : (1996249/50000000 : ℝ) < insideCost (matrixOf E) w Z := by
  apply uniform_cut_floor E sy ir tf hw (M:=(101/1000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (fun _ _=>dencap) _ (fun _=>prcap) bad Z
  intro μ cap
  have g:=CheapCutTwoRoots.low_gap (T:=(2397/100000 : ℝ)) (by norm_num) cap (by norm_num) (2147797/6849250000 : ℝ) (by norm_num)
  linarith only [g]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cut_floor_2397
