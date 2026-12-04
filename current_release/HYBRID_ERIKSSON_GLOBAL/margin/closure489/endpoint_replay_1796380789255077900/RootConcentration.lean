import RootMean
import CheapArithmetic
namespace CheapCutTwoRoots
open Law
variable {I : Type} [Fintype I]

theorem concentration (p : Law I) (d : I→ℝ) {r q σ : ℝ} (d0 : ∀ i,0≤d i)
    (qr:q≤r) (r0:0≤r) (r1:r≤rh) (s1:σ≤28/1000000000)
    (moment : p.E (fun i=>if d i≤q then 119/1000000 else (d i-r)^2)≤r*σ) :
    p.E (fun i=>if d i≤q then (1:ℝ) else 0)≤pCap ∧ p.E (fun i=>|d i-r|)≤epsCap := by
  let l i:ℝ:=if d i≤q then 1 else 0
  let h i:=if d i≤q then 0 else |d i-r|
  have l0 i : 0≤l i := by dsimp [l];split <;> norm_num
  have h0 i : 0≤h i := by dsimp [h];split <;> positivity
  have split_m (i:I) : (if d i≤q then 119/1000000 else (d i-r)^2)=(119/1000000)*l i+(h i)^2 := by
    by_cases low:d i≤q <;> simp [h,l,low,sq_abs]
  rw [p.cong split_m,p.add,p.scale] at moment
  have smax : r*σ≤rh*(28/1000000000) := (mul_le_mul_of_nonneg_left s1 r0).trans (mul_le_mul_of_nonneg_right r1 (by norm_num))
  obtain ⟨_,_,_,ceiling,e0,sq⟩:=enclosure
  have positive:p.E (fun i=>h i^2)≥0 := p.nonneg (fun i=>sq_nonneg (h i))
  have from_m:(119/1000000)*p.E l ≤ r*σ := (le_add_of_nonneg_right positive).trans moment
  have lp:p.E l≤pCap := by
    apply le_of_mul_le_mul_left (a:=(119/1000000:ℝ)) _ (by norm_num)
    exact (from_m.trans (smax.trans ceiling)).trans_eq (mul_comm _ _)
  have hp:p.E h≤epsCap-rh*pCap := by
    have top:(p.E h)^2≤(epsCap-rh*pCap)^2 := by
      have drop:p.E (fun i=>h i^2)≤(119/1000000)*p.E l+p.E (fun i=>h i^2) := le_add_of_nonneg_left (mul_nonneg (by norm_num) (p.nonneg l0))
      exact (p.sq_mean h).trans (drop.trans (moment.trans (smax.trans sq)))
    nlinarith only [top,e0,sq_nonneg (p.E h-(epsCap-rh*pCap))]
  have ds (i:I) : |d i-r|≤r*l i+h i := by
    by_cases low:d i≤q
    · simp [l,h,low,abs_of_nonpos (sub_nonpos.mpr (low.trans qr)),d0 i]
    · simp [l,h,low]
  have sum:=p.mono ds
  rw [p.add,p.scale] at sum
  have a: r*p.E l≤rh*pCap := (mul_le_mul_of_nonneg_left lp r0).trans (mul_le_mul_of_nonneg_right r1 (by norm_num [pCap]))
  exact ⟨lp,by linarith only [sum,a,hp]⟩
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.concentration

