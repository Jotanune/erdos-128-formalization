import Rigidity_ChvatalFrame
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel
noncomputable section

def hand (s t : ℝ) : Fin 12→ℝ := ![0,1/6-s,t,1/6-t,t,0,0,0,1/6-t,0,s,0]

theorem hand_cost (s t : ℝ) : energy A (hand s t)=(s+t)*(1/6-t) := by
  let f:=hand s t
  have r0 := row_sum f (0 : Fin 12)
  change row A f 0=(∑ j∈{1,2,3,4},f j) at r0
  simp only [sum_insert (by decide : (1:Fin 12)∉({2,3,4} : Finset (Fin 12))),sum_insert (by decide : (2:Fin 12)∉({3,4} : Finset (Fin 12))),sum_insert (by decide : (3:Fin 12)∉({4} : Finset (Fin 12))),sum_singleton] at r0
  have r1 := row_sum f (1 : Fin 12)
  change row A f 1=(∑ j∈{0,5,6,7},f j) at r1
  simp only [sum_insert (by decide : (0:Fin 12)∉({5,6,7} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({6,7} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({7} : Finset (Fin 12))),sum_singleton] at r1
  have r2 := row_sum f (2 : Fin 12)
  change row A f 2=(∑ j∈{0,5,6,8},f j) at r2
  simp only [sum_insert (by decide : (0:Fin 12)∉({5,6,8} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({6,8} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({8} : Finset (Fin 12))),sum_singleton] at r2
  have r3 := row_sum f (3 : Fin 12)
  change row A f 3=(∑ j∈{0,5,9,10},f j) at r3
  simp only [sum_insert (by decide : (0:Fin 12)∉({5,9,10} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({9,10} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at r3
  have r4 := row_sum f (4 : Fin 12)
  change row A f 4=(∑ j∈{0,7,9,11},f j) at r4
  simp only [sum_insert (by decide : (0:Fin 12)∉({7,9,11} : Finset (Fin 12))),sum_insert (by decide : (7:Fin 12)∉({9,11} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at r4
  have r5 := row_sum f (5 : Fin 12)
  change row A f 5=(∑ j∈{1,2,3,11},f j) at r5
  simp only [sum_insert (by decide : (1:Fin 12)∉({2,3,11} : Finset (Fin 12))),sum_insert (by decide : (2:Fin 12)∉({3,11} : Finset (Fin 12))),sum_insert (by decide : (3:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at r5
  have r6 := row_sum f (6 : Fin 12)
  change row A f 6=(∑ j∈{1,2,9,10},f j) at r6
  simp only [sum_insert (by decide : (1:Fin 12)∉({2,9,10} : Finset (Fin 12))),sum_insert (by decide : (2:Fin 12)∉({9,10} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at r6
  have r7 := row_sum f (7 : Fin 12)
  change row A f 7=(∑ j∈{1,4,8,10},f j) at r7
  simp only [sum_insert (by decide : (1:Fin 12)∉({4,8,10} : Finset (Fin 12))),sum_insert (by decide : (4:Fin 12)∉({8,10} : Finset (Fin 12))),sum_insert (by decide : (8:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at r7
  have r8 := row_sum f (8 : Fin 12)
  change row A f 8=(∑ j∈{2,7,9,11},f j) at r8
  simp only [sum_insert (by decide : (2:Fin 12)∉({7,9,11} : Finset (Fin 12))),sum_insert (by decide : (7:Fin 12)∉({9,11} : Finset (Fin 12))),sum_insert (by decide : (9:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at r8
  have r9 := row_sum f (9 : Fin 12)
  change row A f 9=(∑ j∈{3,4,6,8},f j) at r9
  simp only [sum_insert (by decide : (3:Fin 12)∉({4,6,8} : Finset (Fin 12))),sum_insert (by decide : (4:Fin 12)∉({6,8} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({8} : Finset (Fin 12))),sum_singleton] at r9
  have r10 := row_sum f (10 : Fin 12)
  change row A f 10=(∑ j∈{3,6,7,11},f j) at r10
  simp only [sum_insert (by decide : (3:Fin 12)∉({6,7,11} : Finset (Fin 12))),sum_insert (by decide : (6:Fin 12)∉({7,11} : Finset (Fin 12))),sum_insert (by decide : (7:Fin 12)∉({11} : Finset (Fin 12))),sum_singleton] at r10
  have r11 := row_sum f (11 : Fin 12)
  change row A f 11=(∑ j∈{4,5,8,10},f j) at r11
  simp only [sum_insert (by decide : (4:Fin 12)∉({5,8,10} : Finset (Fin 12))),sum_insert (by decide : (5:Fin 12)∉({8,10} : Finset (Fin 12))),sum_insert (by decide : (8:Fin 12)∉({10} : Finset (Fin 12))),sum_singleton] at r11
  change (∑ i,f i*row A f i)/2=_
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  change ((f 0*row A f 0)+((f 1*row A f 1)+((f 2*row A f 2)+((f 3*row A f 3)+((f 4*row A f 4)+((f 5*row A f 5)+((f 6*row A f 6)+((f 7*row A f 7)+((f 8*row A f 8)+((f 9*row A f 9)+((f 10*row A f 10)+(f 11*row A f 11))))))))))))/2=_
  rw [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]
  change ((0*((1/6-s)+(t+((1/6-t)+t))))+(((1/6-s)*(0+(0+(0+0))))+((t*(0+(0+(0+(1/6-t)))))+(((1/6-t)*(0+(0+(0+s))))+((t*(0+(0+(0+0))))+((0*((1/6-s)+(t+((1/6-t)+0))))+((0*((1/6-s)+(t+(0+s))))+((0*((1/6-s)+(t+((1/6-t)+s))))+(((1/6-t)*(t+(0+(0+0))))+((0*((1/6-t)+(t+(0+(1/6-t)))))+((s*((1/6-t)+(0+(0+0))))+(0*(t+(0+((1/6-t)+s)))))))))))))))/2=_
  ring

theorem fundamental_triangle {s t : ℝ} (t0 : 0≤t) (order : t≤s) (cap : s≤1/12)
    (law : capacities (laws s t)) : beta A (laws s t)≤1/64 := by
  have box : hand s t∈halves (laws s t) := by
    refine ⟨?_,?_⟩
    · intro i;fin_cases i
      · change 0≤0 ∧ 0≤s;constructor <;> linarith
      · change 0≤1/6-s ∧ 1/6-s≤1/6-s;constructor <;> linarith
      · change 0≤t ∧ t≤s;constructor <;> linarith
      · change 0≤1/6-t ∧ 1/6-t≤1/6-t;constructor <;> linarith
      · change 0≤t ∧ t≤t;constructor <;> linarith
      · change 0≤0 ∧ 0≤1/6-s;constructor <;> linarith
      · change 0≤0 ∧ 0≤t;constructor <;> linarith
      · change 0≤0 ∧ 0≤1/6-t;constructor <;> linarith
      · change 0≤1/6-t ∧ 1/6-t≤1/6-t;constructor <;> linarith
      · change 0≤0 ∧ 0≤1/6-s;constructor <;> linarith
      · change 0≤s ∧ s≤s;constructor <;> linarith
      · change 0≤0 ∧ 0≤t;constructor <;> linarith
    · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change (0+((1/6-s)+(t+((1/6-t)+(t+(0+(0+(0+((1/6-t)+(0+(s+0)))))))))))=1/2
      ring
  apply (beta_le law box).trans;rw [hand_cost]
  have pay:=mul_nonneg (show 0≤1/12-s by linarith) (show 0≤1/6-t by linarith)
  nlinarith only [pay,sq_nonneg (t-1/24)]
end
end SparseHalfSuite.ChvatalModel
#print axioms SparseHalfSuite.ChvatalModel.hand_cost
#print axioms SparseHalfSuite.ChvatalModel.fundamental_triangle
