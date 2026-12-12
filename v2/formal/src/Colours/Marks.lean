import Colours.Reduce

/-! The first colours and internal bits select a row before any later site is sampled. -/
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

def View.key1 (v : View) : ℕ :=
  (v.col 0).val

def View.key2 (v : View) : ℕ :=
  (((v.col 0).val*3+(v.col 1).val)*2+(v.adj 0 1).toNat)

def View.key3 (v : View) : ℕ :=
  ((((((v.col 0).val*3+(v.col 1).val)*3+(v.col 2).val)*2+(v.adj 0 1).toNat)*2+(v.adj 0 2).toNat)*2+(v.adj 1 2).toNat)

def View.key4 (v : View) : ℕ :=
  ((((((((((v.col 0).val*3+(v.col 1).val)*3+(v.col 2).val)*3+(v.col 3).val)*2+(v.adj 0 1).toNat)*2+(v.adj 0 2).toNat)*2+(v.adj 0 3).toNat)*2+(v.adj 1 2).toNat)*2+(v.adj 1 3).toNat)*2+(v.adj 2 3).toNat)

def View.key5 (v : View) : ℕ :=
  (((((((((((((((v.col 0).val*3+(v.col 1).val)*3+(v.col 2).val)*3+(v.col 3).val)*3+(v.col 4).val)*2+(v.adj 0 1).toNat)*2+(v.adj 0 2).toNat)*2+(v.adj 0 3).toNat)*2+(v.adj 0 4).toNat)*2+(v.adj 1 2).toNat)*2+(v.adj 1 3).toNat)*2+(v.adj 1 4).toNat)*2+(v.adj 2 3).toNat)*2+(v.adj 2 4).toNat)*2+(v.adj 3 4).toNat)

def View.keyJ (v : View) : ℕ :=
  (((v.col 1).val*3+(v.col 2).val)*2+(v.adj 1 2).toNat)

abbrev Table := ℕ → ℕ → ℕ

theorem label_mean (hp : Normalized p) (w : V → ℝ) (χ : V → Fin 3) (i : Fin 3) :
    lawMean (sample w p) (fun x=>mask χ i x.1) = z w χ i :=
  (sample_erase hp w (mask χ i)).trans (mask_mass w χ i)

theorem sample_D (hp : Normalized p) (w : V → ℝ) (A : V → V → ℝ) :
    lawMean (sample w p) (fun x=>D A w x.1) = rho A w :=
  sample_erase hp w (D A w)

theorem sample_flow (hp : Normalized p) (w : V → ℝ) (A : V → V → ℝ)
    (χ : V → Fin 3) (i : Fin 3) :
    lawMean (sample w p) (fun x=>mask χ i x.1*D A w x.1) = flow A w χ i :=
  (sample_erase hp w (fun x=>mask χ i x*D A w x)).trans (mask_mean w χ i _)

theorem sample_part (hp : Normalized p) (w : V → ℝ) (A : V → V → ℝ)
    (χ : V → Fin 3) (i j : Fin 3) :
    lawMean (sample w p) (fun x=>mask χ i x.1*D A (part w χ j) x.1) = e A w χ i j :=
  (sample_erase hp w (fun x=>mask χ i x*D A (part w χ j) x)).trans (mask_mean w χ i _)

theorem Coins.toss_part (hp : Coins G A p B) (w : V → ℝ) (χ : V → Fin 3)
    (i : Fin 6) (j : Fin 3) (x : V) :
    lawMean (sample w p) (fun y=>toss B i x y*mask χ j y.1) = D A (part w χ j) x := by
  rw [hp.toss_conditional w i x (mask χ j)]
  simp_rw [mul_comm (A x _)]
  exact mask_mean w χ j (A x)

theorem Coins.toss_both (hp : Coins G A p B) (w : V → ℝ) (χ : V → Fin 3)
    (i : Fin 6) (j : Fin 3) (x : V) :
    lawMean (sample w p) (fun y=>mask χ j y.1*toss B i x y) = D A (part w χ j) x := by
  simp_rw [mul_comm (mask χ _ _)]
  apply hp.toss_part

omit [Fintype V] [Fintype Ω] in
theorem label_real (χ : V → Fin 3) (B : Reader V Ω) (x : Draw V Ω) (i : Fin 6) (j : Fin 3) :
    ((view χ B x).label i j : ℝ)=mask χ j (x i).1 := by
  simp only [View.label,view,mask,Int.cast_ite,Int.cast_one,Int.cast_zero]

omit [Fintype V] [Fintype Ω] in
theorem edge_real (χ : V → Fin 3) (B : Reader V Ω) (x : Draw V Ω) (i j : Fin 6)
    (h : i≤j) : ((view χ B x).edge i j : ℝ)=toss B i (x i).1 (x j) := by
  simp only [View.edge,view,toss,one,max_eq_right h,min_eq_left h,
    Int.cast_ite,Int.cast_one,Int.cast_zero]

omit [Fintype V] [Fintype Ω] in
theorem equal_real (χ : V → Fin 3) (B : Reader V Ω) (x : Draw V Ω) (i j : Fin 6) :
    ((view χ B x).equal i j : ℝ)=mask χ (χ (x i).1) (x j).1 := by
  simp only [View.equal,view,mask,Int.cast_ite,Int.cast_one,Int.cast_zero]
  simp only [eq_comm]

end
end L128.Colours
#print axioms L128.Colours.sample_part
#print axioms L128.Colours.Coins.toss_both
#print axioms L128.Colours.edge_real
