import Projection.Leverage

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Cover Lanes
namespace Nine

structure Account where
  a : Ordinate
  b : Ordinate
  i : Ordinate
  j : Ordinate

def residual (p : Account) (g c : ℕ→Blend) (k : ℕ) :=
  Blend.add (Blend.scalar (40320*10^24) (pair p.a p.b k))
    (Blend.add (Blend.scalar (-(10^24)) (g k))
      (Blend.add (Blend.scalar (-2) (c k))
        (Blend.scalar (-(10080*10^20)) (stress p.i p.j k))))

def check (p : Account) (g c : ℕ→Blend) :=
  each 1897 fun k=>(residual p g c k).test

def plus (g c : ℕ→Blend) (k : ℕ) := (g k).add (c k)

variable [Fintype V] {g c : ℕ→Blend} {p : Account}
  {t : ℝ} {tf : TriangleFree G}

theorem addition (hg : 0 ≤ expect tf w level9 (fun i=>(g i).eval t))
    (hc : 0 ≤ expect tf w level9 (fun i=>(c i).eval t)) :
    0 ≤ expect tf w level9 (fun i=>(plus g c i).eval t) := by
  simp only [plus,Blend.add_eval,expect_add]
  exact add_nonneg hg hc

theorem sound (hw : Normalized w) (hr : Sale.During (density G w))
    (h : check p g c=true)
    (hg : 0 ≤ expect tf w level9 (fun i=>(g i).eval (Sale.time (density G w))))
    (hc : 0 ≤ expect tf w level9 (fun i=>(c i).eval (Sale.time (density G w)))) :
    Affine.Good tf w (anchor p.a p.b) := by
  have ht:=Sale.time_ok hr
  have hp : expect tf w level9 (fun _=>0) ≤
      expect tf w level9 (fun i=>(residual p g c i).eval (Sale.time (density G w))) := by
    apply expect_mono tf level9 hw
    intro i hi
    rw [size9] at hi
    exact Blend.positive (each_iff.mp h i hi) ht.1 ht.2
  have hz : expect tf w level9 (fun _=>0)=0 := by simp [expect,lawMean]
  rw [hz] at hp
  simp only [residual,Blend.add_eval,Blend.scalar_eval,expect_add,expect_mul,
    no_stress tf hw] at hp
  norm_num at hp
  unfold Affine.Good
  linarith only [hg,hc,hp,compound tf hw p.a p.b]

def fixedFee : Coupon := ⟨⟨295000,314214⟩,1,260000,[(0,⟨1,1,1⟩)]⟩
def claim (sample : ℕ→Account) (s : Slab) (x : Lanes.Term) :=
  let p:=sample x.ident
  decide (59/200≤s.support.lo ∧ s.support.hi≤157107/500000) &&
    fixedFee.tests (fun _=>anchor p.a p.b) s x

def Certified (p : Account) : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V→ℝ},
    Selection.Partitions.{u} → ∀ (tf : TriangleFree G), Normalized w →
    NoCheapHalf G w (23/1000) → Sale.During (density G w) →
    Affine.Good tf w (anchor p.a p.b)

theorem collected {pool : ℕ→Account}
    (h : checks .nine (claim pool)=true)
    (hof : ∀ i,Certified.{u} (pool i)) {p : Program} (hp : p∈programs)
    (bcl : Selection.Partitions.{u}) :
    Paid.{u} p.slab (p.rows.filter (tagged .nine p.slab)) := by
  intro V _ G w tf hw ce hr x hx
  have he:=extracted h hp hx
  simp only [claim,Bool.and_eq_true,decide_eq_true_eq] at he
  have hl : ((59/200:ℚ):ℝ)≤p.slab.support.lo := by exact_mod_cast he.1.1
  have hu : (p.slab.support.hi:ℝ)≤((157107/500000:ℚ):ℝ) := by exact_mod_cast he.1.2
  push_cast at hl hu
  exact Coupon.paid tf hw hr
    (fun _=>hof x.ident bcl tf hw ce ⟨hl.trans hr.1,hr.2.trans hu⟩) he.2

end Nine

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Nine.addition
#print axioms L128.Bound23.Price.Projection.Nine.sound
#print axioms L128.Bound23.Price.Projection.Nine.collected
