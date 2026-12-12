import Colours.Wings

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

variable {θ : V → ℝ}

open L128.Balance.Gram (MatrixBlock Booklet catalogue catalogue_valid)

variable {d : Booklet}
omit [Fintype V] [Fintype Ω] in
theorem col_draw (x : Draw V Ω) (i : Fin 6) :
    (view χ B x).col i=χ (x i).1 := rfl

theorem nonneg03 (hd : d.Valid)
    :
    0 ≤ lawMean (sample w p) (fun a=>
      lawMean (sample w p) (fun b=>
      lawMean (sample w p) (fun c=>
      lawMean (sample w p) (fun l=>
      lawMean (sample w p) (fun e=>
      lawMean (sample w p) (fun f=>
      (mark03 d (view χ B (six a b c l e f)):ℝ))))))) := by
  let σ : Order := (Equiv.swap (0:Fin 6) 3).trans (Equiv.swap 1 4)
  have H := square_triple hd 0 σ w p (w03f χ B)
  have x0 : σ 0=3 := rfl
  have x1 : σ 1=4 := rfl
  simp only [w03f,shift,x0,x1] at H
  simp (disch := decide) only [mark03,w03v,adj_draw,col_draw,
    six_0,six_1,six_2,six_3,six_4,six_5]
  exact H

theorem nonneg22 (hd : d.Valid)
    (a b : Site V Ω) :
    0 ≤ lawMean (sample w p) (fun c=>
      lawMean (sample w p) (fun l=>
      lawMean (sample w p) (fun e=>
      lawMean (sample w p) (fun f=>
      (mark22 d (view χ B (six a b c l e f)):ℝ))))) := by
  let σ : Order := Equiv.swap 2 4
  have H := square_pair hd (view χ B (six a b a a a a)).key2 σ w p (w22f χ B a b)
  have x0 : σ 2=4 := rfl
  simp only [w22f,shift,x0] at H
  simp (disch := decide) only [mark22,w22v,adj_draw,col_draw,
    six_0,six_1,six_2,six_3,six_4,six_5,fixed_2 (g:=a)]
  exact H

theorem nonneg41 (hd : d.Valid)
    (a b c l : Site V Ω) :
    0 ≤ lawMean (sample w p) (fun e=>
      lawMean (sample w p) (fun f=>
      (mark41 d (view χ B (six a b c l e f)):ℝ))) := by
  have H := square_one hd (view χ B (six a b c l a a)).key4 (sample w p) (w41f χ B a b c l)
  simp only [w41f] at H
  simp (disch := decide) only [mark41,w41v,adj_draw,col_draw,
    six_0,six_1,six_2,six_3,six_4,six_5,fixed_4 (g:=a)]
  exact H

theorem nonneg12 (h : Setting G w A χ θ p B) (hd : d.Valid)
    (a : Site V Ω) :
    0 ≤ lawMean (sample w p) (fun b=>
      lawMean (sample w p) (fun c=>
      lawMean (sample w p) (fun l=>
      lawMean (sample w p) (fun e=>
      lawMean (sample w p) (fun f=>
      (mark12 d (view χ B (six a b c l e f)):ℝ)))))) := by
  let σ : Order := Equiv.swap 1 3
  have H := square_pair hd (view χ B (six a a a a a a)).key1 σ w p (w12f χ B a)
  have x0 : σ 1=3 := rfl
  simp only [w12f,shift,x0] at H
  simp (disch := decide) only [mark12,w12v,adj_draw,col_draw,
    six_0,six_1,six_2,six_3,six_4,six_5,fixed_1 (g:=a),lawMean_const h.norm]
  exact H

theorem nonneg31 (h : Setting G w A χ θ p B) (hd : d.Valid)
    (a b c : Site V Ω) :
    0 ≤ lawMean (sample w p) (fun l=>
      lawMean (sample w p) (fun e=>
      lawMean (sample w p) (fun f=>
      (mark31 d (view χ B (six a b c l e f)):ℝ)))) := by
  have H := square_one hd (view χ B (six a b c a a a)).key3 (sample w p) (w31f χ B a b c)
  simp only [w31f] at H
  simp (disch := decide) only [mark31,w31v,adj_draw,col_draw,
    six_0,six_1,six_2,six_3,six_4,six_5,fixed_3 (g:=a),lawMean_const h.norm]
  exact H

end
end L128.Colours
#print axioms L128.Colours.nonneg03
#print axioms L128.Colours.nonneg22
#print axioms L128.Colours.nonneg41
#print axioms L128.Colours.nonneg12
#print axioms L128.Colours.nonneg31
