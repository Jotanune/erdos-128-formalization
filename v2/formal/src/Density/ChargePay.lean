import Density.Coordinates

/-! Conditional means for all four sizes of common tuple. The order of
the positions in the second wing is respected by shifting seed addresses. -/
namespace L128.Density
open Erdos128 L128.Flags
open L128.Balance.Gram (Booklet)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
universe u v
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w : V → ℝ} {Ω : Type v} [Fintype Ω] {p : Ω → ℝ} {B : Reader V Ω}

theorem charge_paid4 (ok : Certified.{u}) (h : Stage G w A p B) {dct : Shelf}
    (hd : dct.Good false) : Earns w p B (charge4 dct) := by
  unfold Earns
  rw [draws h.norm]
  refine mean_nonnegative h.norm fun a=>?_
  refine mean_nonnegative h.norm fun b=>?_
  refine mean_nonnegative h.norm fun c=>?_
  refine mean_nonnegative h.norm fun d=>?_
  simp (disch := decide) only [charge4,key4,head4,tail4,signature4,seen,
    at0,at1,at2,at3,at4,at5,at6,at7]
  cases hcase : dct.find (code4 B a b c d) with
  | none =>
    unfold code4 at hcase
    simp only [Shelf.pay,hcase,Int.cast_zero,lawMean_const h.norm,le_refl]
  | some s =>
    have H:=Band.paid4 ok h (hd.find hcase).1 (mark4 B a b c d)
    unfold code4 at hcase
    simp only [Shelf.pay,hcase]
    simp only [twice,product_unpack,Mark.pair,Mark.last,edge,mark4] at H
    exact H

theorem charge_paid6 (ok : Certified.{u}) (h : Stage G w A p B) {dct : Shelf}
    (hd : dct.Good true) : Earns w p B (charge6 dct) := by
  unfold Earns
  rw [draws h.norm]
  refine mean_nonnegative h.norm fun a=>?_
  refine mean_nonnegative h.norm fun b=>?_
  refine mean_nonnegative h.norm fun c=>?_
  refine mean_nonnegative h.norm fun d=>?_
  refine mean_nonnegative h.norm fun e=>?_
  refine mean_nonnegative h.norm fun f=>?_
  simp (disch := decide) only [charge6,key6,head6,signature6,seen,
    at0,at1,at2,at3,at4,at5,at6,at7]
  cases hcase : dct.find (code6 B a b c d e f) with
  | none =>
    unfold code6 at hcase
    simp only [Shelf.pay,hcase,Int.cast_zero,lawMean_const h.norm,le_refl]
  | some s =>
    have H:=Band.paid6 ok h (hd.find hcase).1 (mark6 B a b c d e f)
    unfold code6 at hcase
    simp only [Shelf.pay,hcase]
    simp only [twice,product_unpack,Mark.pair,Mark.last,edge,mark6] at H
    exact H

end
end L128.Density
#print axioms L128.Density.charge_paid4
#print axioms L128.Density.charge_paid6
