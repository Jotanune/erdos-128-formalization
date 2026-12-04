import Main_ForestNeighbourThreshold
namespace SparseHalfSuite.Cuts.NeighbourExpressions
open Forest ForestArithmetic QInterval
noncomputable section

def bandCheck (b : OuterRecord) (w : Witness) : Bool:=
  decide (regularBox b bandBottom ∧ b.zl≤b.zh) && match w with
  | .quadratic a tail=>quadraticCheck (bandBox b) a tail
  | .marked budget=>budget.checked (bandBox b)

theorem neighbour_band_sound {x z i L : ℝ} (b : OuterRecord) (T : ℚ) (w : Witness)
    (tv : bandBottom≤T) (vu : T≤bandTop) (verified : bandCheck b w=true) (input : InBox (coord4 x z i L) b.box)
    (phys : ForestOuter T x z i L) : ¬NeighbourOuter T x z i L := by
  simp only [bandCheck,Bool.and_eq_true,decide_eq_true_eq] at verified
  obtain ⟨⟨⟨t0,xx,xb,zl,zh,ll⟩,order⟩,ok⟩:=verified
  have tp:=t0.trans tv
  have reg : regularBox b T:=⟨tp,xx,xb,zl,zh,ll⟩
  have inside:=point_in_band b T reg tv vu order input phys
  have xs:=input 0;have cs:=input 2
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xs
  change (b.il:ℝ)≤ i ∧ i≤b.ih at cs
  have small : (b.xh:ℝ)<1/2 := by rw [←show ((1/2:ℚ):ℝ)=1/2 by norm_num];exact Rat.cast_lt.mpr xb
  have xlo : 1/3≤(b.xl:ℝ) := by rw [←show ((1/3:ℚ):ℝ)=1/3 by norm_num];exact Rat.cast_le.mpr xx
  have xp : 0<x := by linarith only [xlo,xs.1]
  have tr : (0:ℝ)≤T := by exact_mod_cast tp
  have ⟨_,cap,den⟩:=outer_density_ceiling phys b input rfl tr xlo small.le (by exact_mod_cast zl) (by exact_mod_cast zh) (by exact_mod_cast ll)
  have jn : 0≤shoreJ T x z := (mul_nonneg (show 0≤4*(T:ℝ) by linarith) (sq_nonneg _)).trans phys.2.2.2.1
  have bx : 0≤b.xyLo:=mul_nonneg (by linarith) (by linarith [show b.xl≤b.xh from Rat.cast_le.mp (xs.1.trans xs.2)])
  have ⟨price,rate⟩:=payment_mono b tv zl order zh bx
  have top:=cap.trans (Rat.cast_le.mpr price)
  have room:=(Rat.cast_le.mpr rate).trans den
  cases w with
  | quadratic a t => exact quadratic_check_excludes tr xp (xs.2.trans_lt small) _ inside a t ok
  | marked v => exact marked_check_excludes tr xp (xs.2.trans_lt small) cs.2 top room jn _ inside v ok
end
end SparseHalfSuite.Cuts.NeighbourExpressions
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.neighbour_band_sound
