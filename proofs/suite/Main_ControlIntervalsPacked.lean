import Main_WindowControlsUniform
open Finset
namespace SparseHalfSuite.ControlIntervals

abbrev radix : Nat := 18446744073709551616
def cut (z j : Nat) : Nat := z >>> (64*j)
def digit (z j : Nat) : Nat := cut z j % radix

theorem cut_succ (z j : Nat) : cut z (j+1)=cut z j/radix := by
  simp only [cut,Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul,Nat.mul_add,Nat.mul_one,pow_add]
  rfl

theorem digit_linear {K : Type} [Fintype K] (a b : K→Nat) {m : Nat}
    (small : ∀ j,j<m → (∑ k,a k*digit (b k) j)<radix) {i : Nat} (hi : i<m) :
    digit (∑ k,a k*b k) i=∑ k,a k*digit (b k) i := by
  have split (j : Nat) : (∑ k,a k*cut (b k) j)=(∑ k,a k*digit (b k) j)+radix*(∑ k,a k*cut (b k) (j+1)) := by
    simp only [mul_sum,←sum_add_distrib,cut_succ]
    apply sum_congr rfl;intro k _
    have h:=Nat.mod_add_div (cut (b k) j) radix
    unfold digit
    calc
      _ = a k*(cut (b k) j%radix+radix*(cut (b k) j/radix)) := by rw [h]
      _ = _ := by ring
  have Div (j : Nat) (hj : j≤m) : cut (∑ k,a k*b k) j=∑ k,a k*cut (b k) j := by
    induction j with
    | zero => simp [cut]
    | succ j ind =>
      rw [cut_succ,ind (by omega),split, Nat.add_mul_div_left _ _ (by decide : 0<radix),
        Nat.div_eq_of_lt (small j (by omega)),Nat.zero_add]
  rw [digit,Div i hi.le,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small i hi)]

def packedProduct {n : Nat} (columns : Fin n→Nat) (i : Fin n) : Nat :=
  ∑ k,digit (columns k) i.val*columns k

theorem packed_entry {n lim : Nat} (columns : Fin n→Nat)
    (bound : ∀ i : Fin n,∀ k,digit (columns k) i.val≤lim) (room : n*(lim*lim)<radix) (i j : Fin n) :
    digit (packedProduct columns i) j.val=∑ k,digit (columns k) i.val*digit (columns k) j.val := by
  apply digit_linear (m:=n) _ _ _ j.isLt
  intro t ht
  have le:=sum_le_sum (s:=univ) (fun k _=>Nat.mul_le_mul (bound i k) (bound ⟨t,ht⟩ k))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  exact le.trans_lt room

end SparseHalfSuite.ControlIntervals
#print axioms SparseHalfSuite.ControlIntervals.cut_succ
#print axioms SparseHalfSuite.ControlIntervals.digit_linear
#print axioms SparseHalfSuite.ControlIntervals.packed_entry
