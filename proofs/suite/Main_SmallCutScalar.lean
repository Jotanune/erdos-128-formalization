import Main_ForestCoordinates
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Scalar guards for the cut of cost at most 401/10000, at the reference price 3/125. -/
theorem small_cut_density {x j : ℝ}
    (cap : j≤401/10000) (completion : j≤401/10000+cutEnvelope x-3/125) :
    j≤(203/2000)*(1-x)^2 := by
  by_cases left : x≤371/1000
  · nlinarith only [cap,mul_nonneg (sub_nonneg.mpr left) (show 0≤1-x+629/1000 by linarith)]
  by_cases middle : x≤3/8
  · rw [cutEnvelope,if_pos middle,Completion.lowerEnvelope] at completion
    nlinarith only [completion,mul_nonneg (show 0≤x-371/1000 by linarith) (sub_nonneg.mpr middle),le_of_not_ge left]
  · rw [cutEnvelope,if_neg middle] at completion
    nlinarith only [completion,sq_nonneg (x-151/401)]

theorem small_cut_price {x : ℝ} (low : 1/3≤x) :
    x*(1/25+cutEnvelope x)≤3/125 := by
  by_cases middle : x≤3/8
  · rw [cutEnvelope,if_pos middle,Completion.lowerEnvelope]
    have cubic := mul_nonneg (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr middle))
      (show 0≤3/2*(x+1/3+3/8)-5/4 by linarith)
    nlinarith only [cubic,middle]
  · rw [cutEnvelope,if_neg middle]
    have := mul_nonneg (sq_nonneg (x-2/5)) (show 0≤x/2+3/20 by linarith)
    linarith only [cut_factor x,this]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.small_cut_density
#print axioms SparseHalfSuite.Cuts.small_cut_price

