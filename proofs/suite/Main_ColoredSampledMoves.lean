import Main_ColoredPhysicalOperands
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

noncomputable def sampled {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (w:V I) (j:Nat) (p:Primitive):ℝ:=
  average (sample w 6) (fun u=>p.payoff j (observation E S u))

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

theorem CutInstance.sample_move (h:CutInstance i E S w x z L) (j:Nat) (r:Fin 28) (mode:ColourMove) (pre:firstFour r)
    (code:r.val=13 ∧ mode=.left ∨ r.val=14 ∧ mode=.right ∨ r.val=15 ∧ mode=.neighbour ∨
      r.val=16 ∧ mode=.unionPair ∨ r.val=18 ∧ mode=.oppositeLR ∨ r.val=19 ∧ mode=.oppositeRL):
    0≤sampled E S w j (.base r):=by
  let m:=markSmall E S (baseFlags r) j (n:=4)
  have pay:=deterministic_integer_prices E S w h.probability
    (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry h.loopless h.minimum mode m
    (mark_positive E S (baseFlags r) j)
  change 0≤average (sample w 6) (fun u=>basePhysical r j (observation E S u))
  dsimp only at pay
  convert pay using 2
  funext u
  rw [basePhysical,gate_four E S r pre,mul_div_assoc,move_normalization mode _ r code]
  unfold cutMove
  have z:(0:Fin 4).castSucc.castSucc=(0:Fin 6):=rfl
  have o:(1:Fin 4).castSucc.castSucc=(1:Fin 6):=rfl
  simp only [observation,dropSite,z,o]
  cases edge:needsEdge mode && !decide (E (u 0) (u 1)) <;>
    simp only [edge,if_true,if_false,Bool.false_eq_true,Int.cast_zero,mul_zero,zero_div,mul_div_assoc]
  rfl

theorem CutInstance.sample_split (h:CutInstance i E S w x z L) (j:Nat):
    0≤sampled E S w j (.base 17):=by
  let m:=markSmall E S (baseFlags 17) j (n:=4)
  have pay:=split_integer_price E h.symmetry h.loopless h.triangleFree S w h.probability h.minimum m (mark_positive E S (baseFlags 17) j)
  change 0≤average (sample w 6) (fun u=>basePhysical 17 j (observation E S u))
  convert pay using 2
  funext u
  rw [basePhysical,gate_four E S (17:Fin 28) (by unfold firstFour;decide +kernel)]
  change m (dropSite (dropSite u))*((20000*edgeSplitNumerator (decide (E (u 0) (u 1))) (decide (E (u 4) (u 5)))
    (decide (u 4∈S)==decide (u 5∈S)) (decide (E (u 0) (u 4))) (decide (E (u 1) (u 4)))
    (decide (E (u 0) (u 5))) (decide (E (u 1) (u 5))):Int):ℝ)/80000=_
  rw [bool_iff];push_cast;ring

theorem CutInstance.sample_fixed (h:CutInstance i E S w x z L) (q:Fin 9) (j:Nat):
    0≤sampled E S w j (.base ⟨11+q.val,by omega⟩):=by
  fin_cases q
  · exact (flag_move_degrees h j).1
  · exact (flag_move_degrees h j).2
  · exact h.sample_move j 13 .left (by unfold firstFour;decide +kernel) (Or.inl ⟨rfl,rfl⟩)
  · exact h.sample_move j 14 .right (by unfold firstFour;decide +kernel) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · exact h.sample_move j 15 .neighbour (by unfold firstFour;decide +kernel) (by simp)
  · exact h.sample_move j 16 .unionPair (by unfold firstFour;decide +kernel) (by simp)
  · exact h.sample_split j
  · exact h.sample_move j 18 .oppositeLR (by unfold firstFour;decide +kernel) (by simp)
  · exact h.sample_move j 19 .oppositeRL (by unfold firstFour;decide +kernel) (by simp)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_move
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_split
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_fixed
