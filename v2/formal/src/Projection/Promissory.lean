import Projection.Exchange
import Projection.Combination
import Chambers.Profiles
import Chambers.Rapid

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Chambers
namespace Sale
def time (ρ : ℝ) := (10000*ρ-2950)/247
def During (ρ : ℝ) := 59/200≤ρ ∧ ρ≤157107/500000
theorem time_ok {ρ : ℝ} (h : During ρ) : 0≤time ρ ∧ time ρ≤1 := by
  unfold time;constructor <;> linarith only [h.1,h.2]
theorem window {ρ : ℝ} (h : During ρ) :
    Hinge.window ⟨295000,319700⟩ (time ρ) ρ := by
  refine ⟨(time_ok h).1,(time_ok h).2,?_⟩
  norm_num [time]
  linarith

structure Request where
  id : Fin 102
  coords : ℕ
  num : ℕ
  pred : ℕ

structure Entry where
  item : Hot
  d : ℕ
  r : ℕ
  q : ℕ

def prepare (f : Request) : Entry := ⟨quick (fifth f.id.val),f.coords,f.num,f.pred+1⟩

def exactCost (u : Hot) (d x y : ℕ) : Blend :=
  let v:=named d x y
  ⟨u.price 0 v,u.price 1 v,u.price 2 v⟩

def charge (a : Entry) (x y : ℕ) : Blend :=
  Blend.weighted a.r a.q (exactCost a.item a.d x y)

def Yields (G : SimpleGraph V) (w : V→ℝ) [Fintype V] (a : Fin 5→V) (f : ℕ→ℕ→Blend) :=
  0 ≤ lawMean (iid w 2) fun x=>lawMean (iid w 2) fun y=>
    (f (tagC (spell G a x)) (tagC (spell G a y))).eval (time (density G w))

theorem ticket [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : During (density G w)) (a : Fin 5→V) (k : Fin 102) (d : ℕ) :
    Yields G w a (exactCost (quick (fifth k.val)) d) := by
  have hn := fifth_valid bcl tf hw ce hr k.val k.isLt (renameRoots d a)
  have hc := (fifth_accept k.val k.isLt).valid
  simp only [Yields,duo_mean,exactCost,quick_eq,Blend.eval,relabel (fifth k.val) hc]
  exact hn

theorem demand [Fintype V] (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : During (density G w)) (a : Fin 5→V) (f : Request) :
    Yields G w a (charge (prepare f)) := by
  have hn := ticket bcl tf hw ce hr a f.id f.coords
  have hc := time_ok hr
  have hh := mul_nonneg (show 0≤(f.num:ℝ)/(f.pred+1:ℕ) by positivity) hn
  unfold Yields at *
  apply hh.trans
  rw [←lawMean_smul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((normalized_iid hw 2).1 i)
  dsimp only
  rw [←lawMean_smul]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ ((normalized_iid hw 2).1 j)
  exact Blend.weighted_le _ (Nat.succ_pos f.pred) _ hc.1 hc.2
end Sale

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Sale.time_ok
#print axioms L128.Bound23.Price.Projection.Sale.window
#print axioms L128.Bound23.Price.Projection.Sale.ticket
#print axioms L128.Bound23.Price.Projection.Sale.demand
