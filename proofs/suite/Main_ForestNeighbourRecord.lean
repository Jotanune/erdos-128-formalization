import Main_ForestNeighbourDomain
import Main_ForestNeighbourChecks
namespace SparseHalfSuite.Cuts.NeighbourExpressions
open Forest ForestArithmetic QInterval
noncomputable section

theorem point_in_priceBox {x z i L : ℝ} (b : OuterRecord) (T : ℚ) (regular : regularBox b T)
    (input : InBox (coord4 x z i L) b.box) (phys : ForestOuter T x z i L) :
    BoxContains (priceBox b T) (prices T x z b.ih (b.priceHi T) (b.denLo T)) := by
  obtain ⟨tp,xx,xb,zl,zh,ll⟩:=regular
  have xs:=input 0;have zs:=input 1
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xs
  change (b.zl:ℝ)≤z ∧ z≤b.zh at zs
  have small : (b.xh:ℝ)<1/2 := by rw [←show ((1/2:ℚ):ℝ)=1/2 by norm_num];exact Rat.cast_lt.mpr xb
  have xlo : 1/3≤(b.xl:ℝ) := by rw [←show ((1/3:ℚ):ℝ)=1/3 by norm_num];exact Rat.cast_le.mpr xx
  have limits:=basic_coordinate_bounds (show 0≤(b.xl:ℝ) by linarith only [xlo]) xs.1 xs.2 small
  dsimp only at limits
  rcases limits with ⟨ylo,yhi,xylo,xyhi,plo,phi,hlo,hhi⟩
  obtain ⟨ml,mu,jl,ju⟩:=energy_coordinate_bounds b T rfl phys (by exact_mod_cast tp)
    xlo xs.1 xs.2 small (by exact_mod_cast zl) zs.1 zs.2 (by exact_mod_cast zh)
  intro k;fin_cases k <;> dsimp only [priceBox,prices,values,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Fin.zero_eta,Contains,OuterRecord.xyLo,OuterRecord.xyHi,point] <;> push_cast
  · exact ⟨ylo,yhi⟩
  · exact ⟨xylo,xyhi⟩
  · exact ⟨plo,phi⟩
  · exact ⟨sub_le_sub_left phi _,sub_le_sub_left plo _⟩
  · exact ⟨hlo,hhi⟩
  · exact ⟨ml,mu⟩
  · exact ⟨jl,ju⟩
  all_goals exact ⟨le_rfl,le_rfl⟩

inductive Witness where
  | quadratic (a b : ℚ)
  | marked (budget : Budget)
deriving Repr

def recordCheck (b : OuterRecord) (T : ℚ) (w : Witness) : Bool :=
  decide (regularBox b T) && match w with
  | .quadratic a tail => quadraticCheck (priceBox b T) a tail
  | .marked budget => budget.checked (priceBox b T)

theorem record_sound {x z i L : ℝ} (b : OuterRecord) (T : ℚ) (w : Witness)
    (verified : recordCheck b T w=true) (input : InBox (coord4 x z i L) b.box)
    (phys : ForestOuter T x z i L) : ¬NeighbourOuter T x z i L := by
  simp only [recordCheck,Bool.and_eq_true,decide_eq_true_eq] at verified
  obtain ⟨reg,ok⟩:=verified
  have inside:=point_in_priceBox b T reg input phys
  obtain ⟨tp,xx,xb,zl,zh,ll⟩:=reg
  have xs:=input 0;have cs:=input 2
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xs
  change (b.il:ℝ)≤ i ∧ i≤b.ih at cs
  have small : (b.xh:ℝ)<1/2 := by rw [←show ((1/2:ℚ):ℝ)=1/2 by norm_num];exact Rat.cast_lt.mpr xb
  have xlo : 1/3≤(b.xl:ℝ) := by rw [←show ((1/3:ℚ):ℝ)=1/3 by norm_num];exact Rat.cast_le.mpr xx
  have xp : 0<x := by linarith only [xlo,xs.1]
  have tr : (0:ℝ)≤T := by exact_mod_cast tp
  have ⟨_,cap,den⟩:=outer_density_ceiling phys b input rfl tr xlo small.le (by exact_mod_cast zl) (by exact_mod_cast zh) (by exact_mod_cast ll)
  have jn : 0≤shoreJ T x z := (mul_nonneg (show 0≤4*(T:ℝ) by linarith) (sq_nonneg _)).trans phys.2.2.2.1
  cases w with
  | quadratic a t => exact quadratic_check_excludes tr xp (xs.2.trans_lt small) _ inside a t ok
  | marked v => exact marked_check_excludes tr xp (xs.2.trans_lt small) cs.2 cap den jn _ inside v ok
end
end SparseHalfSuite.Cuts.NeighbourExpressions
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.point_in_priceBox
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.record_sound
