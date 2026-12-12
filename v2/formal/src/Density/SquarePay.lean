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

theorem square_paid0 (h : Stage G w A p B) {dct : Booklet} (hd : dct.Valid) :
    Earns w p B (square0 dct) := by
  unfold Earns
  rw [draws h.norm]

  let σ : Order := ((Equiv.swap (0:Rank) 4).trans ((Equiv.swap (1:Rank) 5).trans (Equiv.swap (2:Rank) 6)))
  have H := square_quad hd 0 σ w p (flag0 B)
  have h0 : σ 0=4 := rfl
  have h1 : σ 1=5 := rfl
  have h2 : σ 2=6 := rfl
  simp only [flag0,shift,h0,h1,h2] at H
  simp (disch := decide) only [square0,front0,back0,seen,
    at0,at1,at2,at3,at4,at5,at6,at7]
  exact H

theorem square_paid2 (h : Stage G w A p B) {dct : Booklet} (hd : dct.Valid) :
    Earns w p B (square2 dct) := by
  unfold Earns
  rw [draws h.norm]
  refine mean_nonnegative h.norm fun a=>?_
  refine mean_nonnegative h.norm fun b=>?_
  let σ : Order := ((Equiv.swap (2:Rank) 5).trans (Equiv.swap (3:Rank) 6))
  have H := square_triple hd (code2 B a b) σ w p (flag2 B a b)
  have h0 : σ 0=0 := rfl
  have h1 : σ 1=1 := rfl
  have h2 : σ 2=5 := rfl
  have h3 : σ 3=6 := rfl
  simp only [flag2,code2,shift,h0,h1,h2,h3] at H
  simp (disch := decide) only [square2,key2,front2,back2,seen,
    at0,at1,at2,at3,at4,at5,at6,at7]
  exact H

theorem square_paid4 (h : Stage G w A p B) {dct : Booklet} (hd : dct.Valid) :
    Earns w p B (square4 dct) := by
  unfold Earns
  rw [draws h.norm]
  refine mean_nonnegative h.norm fun a=>?_
  refine mean_nonnegative h.norm fun b=>?_
  refine mean_nonnegative h.norm fun c=>?_
  refine mean_nonnegative h.norm fun d=>?_
  let σ : Order := (Equiv.swap (4:Rank) 6)
  have H := square_pair hd (code4 B a b c d) σ w p (flag4 B a b c d)
  have h0 : σ 0=0 := rfl
  have h1 : σ 1=1 := rfl
  have h2 : σ 2=2 := rfl
  have h3 : σ 3=3 := rfl
  have h4 : σ 4=6 := rfl
  simp only [flag4,code4,shift,h0,h1,h2,h3,h4] at H
  simp (disch := decide) only [square4,key4,front4,back4,seen,
    at0,at1,at2,at3,at4,at5,at6,at7]
  exact H

theorem square_paid6 (h : Stage G w A p B) {dct : Booklet} (hd : dct.Valid) :
    Earns w p B (square6 dct) := by
  unfold Earns
  rw [draws h.norm]
  refine mean_nonnegative h.norm fun a=>?_
  refine mean_nonnegative h.norm fun b=>?_
  refine mean_nonnegative h.norm fun c=>?_
  refine mean_nonnegative h.norm fun d=>?_
  refine mean_nonnegative h.norm fun e=>?_
  refine mean_nonnegative h.norm fun f=>?_
  have H := square_one hd (code6 B a b c d e f) (sample w p) (flag6 B a b c d e f)
  simp only [flag6,code6] at H
  simp (disch := decide) only [square6,key6,front6,back6,seen,
    at0,at1,at2,at3,at4,at5,at6,at7]
  exact H

end
end L128.Density
#print axioms L128.Density.square_paid0
#print axioms L128.Density.square_paid2
#print axioms L128.Density.square_paid4
#print axioms L128.Density.square_paid6
