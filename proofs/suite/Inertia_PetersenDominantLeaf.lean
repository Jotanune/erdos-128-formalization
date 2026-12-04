import Inertia_PetersenLeafResponse
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem dominant_leaf (table : CubicPanelCensus) (C : J→Fin 10→Fin 10→Bool)
    (allowed : ∀ j,CubicPanel (C j) ∨ ∀ s t,C j s t=false) (a : ℝ) (b : V J)
    (an : 0≤a) (bn : ∀ j,0≤b j) (r : J) (bad : ¬pointFour (C r))
    (dominant : 3*((∑ j,b j)-b r)≤b r) :
    ∃ (i : Fin 60) (v : J→V (Fin 10)),(∀ j,Five (v j)) ∧
       2*a^2+(∑ j,leafBill (panelMatrix (C j)) a (b j) i (v j))≤2*(a+∑ j,b j)^2 := by
  classical
  have c := (allowed r).resolve_right (fun empty=>bad (fun i=>⟨0,by simp [handCross,panelBits,empty]⟩))
  obtain ⟨i,k,low⟩ := ((table _ c).2.1).resolve_left bad
  choose other cap using fun j=>allowed_seven (allowed j) i
  let v j := hand (if j=r then k else other j)
  let n := ∑ j,b j
  let rebate j : ℝ := if j=r then 4*b r else 0
  have each j : leafBill (panelMatrix (C j)) a (b j) i (v j)≤
      a*(7*b j-rebate j)+2*(b j)^2 := by
    unfold leafBill v;simp only [interior_hand,←cast_hand_cross]
    by_cases eq : j=r
    · subst j;simp only [if_true,rebate]
      have h : (handCross (C r) i k:ℝ)≤3 := by exact_mod_cast low
      linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg an (bn r))]
    · simp only [if_neg eq,rebate,sub_zero]
      have h : (handCross (C j) i (other j):ℝ)≤7 := by exact_mod_cast cap j
      linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg an (bn j))]
  have sum := sum_le_sum (s:=univ) (fun j _=>each j)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,rebate,sum_ite_eq',mem_univ,if_true] at sum
  have ss := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left
    (single_le_sum (f:=b) (fun l _=>bn l) (mem_univ j)) (bn j))
  rw [←sum_mul] at ss
  simp only [←sq] at ss
  have budget := mul_le_mul_of_nonneg_left dominant an
  refine ⟨i,v,fun j=>hand_five _,?_⟩
  nlinarith only [sum,ss,budget]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.dominant_leaf
