import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports

def encode : ℕ→(ℕ→Bool)→ℕ
  | 0,_=>0
  | n+1,p=>Nat.bit (p 0) (encode n (fun i=>p (i+1)))

theorem encode_small (n : ℕ) (p : ℕ→Bool) : encode n p<2^n := by
  induction n generalizing p with
  | zero=>norm_num [encode]
  | succ n ih=>
    have lim:=ih (fun i=>p (i+1))
    cases h:p 0 <;> simp [encode,h,Nat.bit,pow_succ] <;> omega

theorem encode_bit (n : ℕ) (p : ℕ→Bool) {j : ℕ} (hj : j<n) : (encode n p).testBit j=p j := by
  induction n generalizing p j with
  | zero=>omega
  | succ n ih=>
    cases j with
    | zero=>simp only [encode,Nat.testBit_bit_zero]
    | succ j=>simpa only [encode,Nat.testBit_bit_succ] using ih (fun i=>p (i+1)) (Nat.lt_of_succ_lt_succ hj)

theorem represents_support (S : Finset (Fin 20)) (core : canonical⊆S) :
    ∃ m : Fin 256,active m.val=S := by
  let p (i : ℕ) := if h:i<8 then decide (extras ⟨i,h⟩∈S) else false
  let m : Fin 256:=⟨encode 8 p,encode_small 8 p⟩
  have bit (k : Fin 8) : m.val.testBit k.val = decide (extras k∈S) := by
    change (encode 8 p).testBit k.val=_
    rw [encode_bit _ _ k.isLt];simp [p,k.isLt]
  have allsites : ∀ i : Fin 20,i∈canonical ∨ ∃ k : Fin 8,extras k=i := by decide +kernel
  refine ⟨m,Finset.ext (fun i=>⟨?_,?_⟩)⟩
  · intro hi
    rcases mem_union.mp hi with a|b
    · exact core a
    · obtain ⟨k,hk,rfl⟩:=mem_image.mp b
      have h: m.val.testBit k.val=true := (mem_filter.mp hk).2
      simpa only [bit,decide_eq_true_eq] using h
  · intro hi
    rcases allsites i with a|⟨k,rfl⟩
    · exact mem_union_left _ a
    · apply mem_union_right;apply mem_image.mpr
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,by simp [bit,hi]⟩,rfl⟩

end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.encode_small
#print axioms SparseHalfSuite.ChvatalModel.Supports.encode_bit
#print axioms SparseHalfSuite.ChvatalModel.Supports.represents_support
