import Inertia_ContactRows
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open Contacts
noncomputable section

def encode : (n : ℕ)→(Fin n→Bool)→ℕ
  | 0,_=>0
  | n+1,b=>Nat.bit (b 0) (encode n (fun i=>b i.succ))

theorem encode_bit (n : ℕ) (b : Fin n→Bool) (i : Fin n) : (encode n b).testBit i=b i := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (ih _ _)

theorem encode_range (n : ℕ) (b : Fin n→Bool) : encode n b<2^n := by
  induction n with
  | zero=>simp [encode]
  | succ n ih=>
    have h := ih (fun i=>b i.succ)
    simp only [encode,pow_succ]
    cases v : b 0 <;> simp [Nat.bit] <;> omega

theorem disjoint_mask {s t n : ℕ} (limit : s<2^n)
    (miss : ∀ i : Fin n,s.testBit i=true → t.testBit i=false) : s &&& t=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and];simp only [Nat.zero_testBit]
  by_cases inside : i<n
  · cases b : s.testBit i
    · rfl
    · simp [miss ⟨i,inside⟩ b]
  · have bigger : 2^n≤2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)
    simp [Nat.testBit_lt_two_pow (limit.trans_le bigger)]

theorem row_sum_fin (weights : List ℤ) (s n : ℕ) (length : weights.length=n) :
    rowSum weights s=∑ i : Fin n,if s.testBit i then weights[i.val]! else 0 := by
  unfold rowSum;rw [length,Fin.sum_univ_eq_sum_range (fun i=>if s.testBit i then weights[i]! else 0) n]
  have changeSum := List.sum_toFinset (fun i=>if s.testBit i then weights[i]! else 0) (l:=List.range n) List.nodup_range
  have eq : (List.range n).toFinset=range n := by ext i;simp
  simpa only [eq] using changeSum.symm

theorem inverse_shape (e : Extension) : e.base.doubledInverse.length=e.base.rows.length ∧
    ∀ p : e.vertices,(e.base.doubledInverse[p.val]!).length=e.base.rows.length := by
  cases e <;> decide

theorem mask_bilinear (e : Extension) (s t : ℕ) :
    bil e.base s t=∑ i : e.vertices, if s.testBit i.val then
      (∑ j : e.vertices,if t.testBit j.val then invZ e i j else 0) else 0 := by
  unfold bil
  rw [row_sum_fin _ s e.base.rows.length (by simp [inverse_shape e])]
  apply sum_congr rfl
  intro i _
  by_cases yes : s.testBit i
  · simp only [yes,if_true]
    have valid : i.val<e.base.doubledInverse.length := (inverse_shape e).1.symm ▸ i.isLt
    have readMap : (e.base.doubledInverse.map (fun v=>rowSum v t))[i.val]! = rowSum (e.base.doubledInverse[i.val]!) t := by
      simp [getElem!_pos,valid]
    rw [readMap,row_sum_fin _ t e.base.rows.length ((inverse_shape e).2 i)]
    rfl
  · simp [yes]

end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.encode_bit
#print axioms SparseHalfSuite.Schur.encode_range
#print axioms SparseHalfSuite.Schur.disjoint_mask
#print axioms SparseHalfSuite.Schur.row_sum_fin
#print axioms SparseHalfSuite.Schur.inverse_shape
#print axioms SparseHalfSuite.Schur.mask_bilinear
