import Rigidity_HammingEquality
import Rigidity_KernelFourPrices

open Finset R3Spectral
namespace SparseHalfSuite.CubePurchase
noncomputable section

abbrev Host := Fin 8 ⊕ Fin 6
def bitHit (j : Fin 8) (k : Fin 6) : Bool := j.val.testBit (k.val/2) == (k.val%2==1)
def sideHit (k l : Fin 6) : Bool := k != l && (k.val/2 == l.val/2)
def contact (s t : Host) : Bool := match s,t with
  | .inl _, .inl _ => false
  | .inl j, .inr k | .inr k, .inl j => bitHit j k
  | .inr k, .inr l => sideHit k l

def room (a : Fin 8 → ℝ) : Host → ℝ := Sum.elim a (fun _ => 1/10)
def ticket (i : Fin 8) (k : Fin 6) : ℕ := if bitHit i k then 0 else 1
def link (s t : Host) : ℝ := if contact s t then 1 else 0
def takeSide (i : Fin 8) (k : Fin 6) : ℝ := (ticket i k : ℝ)/10

theorem cube_tariffs :
    (∀ i : Fin 8, ∑ k, ticket i k = 3) ∧
    (∀ i j : Fin 8, (∑ k, if bitHit j k then ticket i k else 0) = distance i j) ∧
    (∀ i k l, sideHit k l = true → ticket i k * ticket i l = 0) ∧
    (∀ i k, ticket i k ≤ 1) := by decide

theorem cube_quota (i : Fin 8) : ∑ k, takeSide i k = 3/10 := by
  simp only [takeSide,←Finset.sum_div,←Nat.cast_sum,cube_tariffs.1]
  norm_num

theorem cube_row (i j : Fin 8) :
    ∑ k : Fin 6, link (.inl j) (.inr k) * takeSide i k = (distance i j : ℝ)/10 := by
  have id (k : Fin 6) : link (.inl j) (.inr k) * takeSide i k =
      (((if bitHit j k then ticket i k else 0 : ℕ) : ℝ)/10) := by
    by_cases h : bitHit j k = true <;> simp [link,contact,takeSide,h]
  simp_rw [id]
  rw [←sum_div,←Nat.cast_sum,cube_tariffs.2.1]

theorem cube_energy (i : Fin 8) (f : Fin 8 → ℝ) :
    energy link (Sum.elim f (takeSide i)) = (∑ j,(distance i j:ℝ)*f j)/10 := by
  let h := takeSide i
  have within (k l : Fin 6) : h k * (link (.inr k) (.inr l) * h l) = 0 := by
    by_cases edge : sideHit k l = true
    · have z := mul_eq_zero.mp (cube_tariffs.2.2.1 i k l edge)
      rcases z with z|z <;> simp [h,takeSide,z]
    · simp [link,contact,edge]
  have rev : (∑ k : Fin 6, h k * ∑ j : Fin 8, link (.inr k) (.inl j)*f j) =
      ∑ j : Fin 8, f j * ∑ k : Fin 6, link (.inl j) (.inr k)*h k := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    change _ = _ * (link (.inr k) (.inl j) * _)
    ring
  have zeros (k : Fin 6) : h k * (∑ l : Fin 6,link (.inr k) (.inr l)*h l) = 0 := by simp [mul_sum,within]
  unfold energy R4Rounding.cost form row
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  change ((∑ j : Fin 8,f j*((∑ k : Fin 8,0*f k)+(∑ k : Fin 6,link (.inl j) (.inr k)*h k))) +
    ∑ k : Fin 6,h k*((∑ j : Fin 8,link (.inr k) (.inl j)*f j)+(∑ l : Fin 6,link (.inr k) (.inr l)*h l)))/2 = _
  simp only [zero_mul,sum_const_zero,zero_add,mul_add,zeros,add_zero,rev,h,cube_row]
  simp_rw [mul_div_assoc',mul_comm (f _)];rw [←sum_div];ring

theorem host_bills {a : Fin 8 → ℝ} (capacity : capacities (room a))
    (extremal : 1/50 ≤ beta link (room a)) (i : Fin 8) : Bills a i := by
  intro f bounds quota
  have physical : Sum.elim f (takeSide i) ∈ halves (room a) := by
    constructor
    · rintro (j|k)
      · exact bounds j
      · change 0 ≤ (ticket i k:ℝ)/10 ∧ (ticket i k:ℝ)/10 ≤ 1/10
        have cap : (ticket i k:ℝ) ≤ 1 := by exact_mod_cast cube_tariffs.2.2.2 i k
        exact ⟨by positivity,by linarith⟩
    · rw [Fintype.sum_sum_type]
      change (∑ j, f j)+(∑ k,takeSide i k)=1/2
      rw [quota,cube_quota];norm_num
  exact extremal.trans ((beta_le capacity physical).trans_eq (cube_energy i f))

end
end SparseHalfSuite.CubePurchase
#print axioms SparseHalfSuite.CubePurchase.cube_tariffs
#print axioms SparseHalfSuite.CubePurchase.cube_quota
#print axioms SparseHalfSuite.CubePurchase.cube_row
#print axioms SparseHalfSuite.CubePurchase.cube_energy
#print axioms SparseHalfSuite.CubePurchase.host_bills

