import Main_RepairedScale
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem clip_switch (x : ℕ→ℝ) (t : ℝ) (i : ℕ) :
    clippedSite x (-t) i= -(clippedSite x t i) := by
  let z:=t*x i
  change max (-1) (min 1 (-t*x i))= -(max (-1) (min 1 z))
  rw [neg_mul]
  change max (-1) (min 1 (-z))= -(max (-1) (min 1 z))
  rcases le_total z (-1) with low|low
  · rw [min_eq_right (by linarith : z≤1),max_eq_left low,min_eq_left (by linarith : 1≤ -z)]
    norm_num
  · rcases le_total z 1 with high|high
    · rw [min_eq_right high,max_eq_right low,min_eq_right (by linarith : -z≤1),max_eq_right (by linarith : -1≤ -z)]
    · rw [min_eq_left high,min_eq_right (by linarith : -z≤1),max_eq_left (by linarith : -z≤ -1)]
      norm_num

theorem charge_switch (g : Graph) (x : ℕ→ℝ) (t : ℝ) : clippedCharge g x (-t)=clippedCharge g x t := by
  let d:=fun i=>vertexWeight g i*clippedSite x t i
  have negD : (fun i=>vertexWeight g i*clippedSite x (-t) i)=(fun i=> -(d i)) := by
    funext i;rw [clip_switch];exact mul_neg _ _
  have pairs : edgeValue g (fun i=> -(d i))=edgeValue g d := by
    funext i j;simp [edgeValue]
  have bill : upperEnergy g (fun i=> -(d i))=upperEnergy g d := by unfold upperEnergy;rw [pairs]
  have sums (s : List ℕ) : (s.map (fun i=> -(d i))).sum= -(s.map d).sum := by
    induction s with
    | nil => simp
    | cons i l ih => simp [ih,add_comm]
  dsimp only [clippedCharge];rw [negD,sums,abs_neg,bill]

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.clip_switch
#print axioms SparseHalfSuite.ReplayBounds.charge_switch
