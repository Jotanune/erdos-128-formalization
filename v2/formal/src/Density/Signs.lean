import Density.Fast

/-! A failed lookup cannot pass the signed test. There is no tolerance for zero. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


open L128.Bound23.Even (perms)
open L128.Host.Plain

def negative : Option ℤ → Bool
  | none => false
  | some z => decide (z<0)

def trial (d : Kit) (start n : ℕ) : Bool :=
  Host.each n fun i=>negative (gather perms (fun x=>compact d (book8.get (start+i)) x))

def Signed (d : Kit) (start n : ℕ) : Prop :=
  ∀ i, i<n → orbit d.score (hostView (book8.get (start+i))) < 0

theorem accept {d : Kit} (hd : d.Ready) {start n : ℕ}
    (h : trial d start n=true) : Signed d start n := by
  intro i hi
  simp only [trial,Host.each_iff] at h
  have H := h i hi
  simp only [compact_eq] at H
  generalize he : gather perms (fun x=>d.fetch (positions (book8.get (start+i)) x))=z at H
  cases z with
  | none => contradiction
  | some z =>
    rw [←gathered hd he]
    exact of_decide_eq_true H

theorem Signed.join {d : Kit} {a m n : ℕ} (h : Signed d a m)
    (g : Signed d (a+m) n) : Signed d a (m+n) := by
  intro k hk
  by_cases hlt : k<m
  · exact h k hlt
  · rw [show a+k=a+m+(k-m) by omega]
    exact g _ (by omega)

theorem Signed.all {d : Kit} (h : Signed d 0 410) : Negative d.score := by
  intro j hj
  simpa only [zero_add] using h j hj

end L128.Density
#print axioms L128.Density.accept
#print axioms L128.Density.Signed.all
