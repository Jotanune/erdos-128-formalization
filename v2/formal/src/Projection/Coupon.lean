import Projection.Cubic

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Cover Lanes

structure Band where
  lo : ℤ
  hi : ℤ
namespace Band
def matchSlab (I : Band) (s : Slab) :=
  decide (s.panel.hosts=410 ∧ (s.panel.nodes=2 ∨ s.panel.nodes=3) ∧
    s.support.lo<s.support.hi ∧
    (I.lo:ℚ)=1000000*s.support.lo ∧ (I.hi:ℚ)=1000000*s.support.hi)
def put (f : Affine) (a : ℤ) (i : ℕ) := 1000000*f.constant i+a*f.linear i
def stamp (I : Band) (f : Affine) (b : Blend) (i : ℕ) :=
  Cubic.times b (put f I.lo i) (put f I.hi i)

variable {I : Band} {s : Slab}
theorem fixed {ρ : ℝ} (h : I.matchSlab s=true) (hr : Holds s.support ρ)
    (f : Affine) (b : Blend) (i : ℕ) :
    (I.stamp f b i).eval (time s ρ)=(1000000*b.eval (time s ρ))*f.value ρ i := by
  obtain ⟨_,_,hl,hx,hy⟩:=of_decide_eq_true h
  have he:=(coordinate hl hr).2.2
  have ha : (I.lo:ℝ)=1000000*s.support.lo := by exact_mod_cast hx
  have hz : (I.hi:ℝ)=1000000*s.support.hi := by exact_mod_cast hy
  rw [stamp,Cubic.times_eval,put,put,Affine.value]
  push_cast
  rw [ha,hz]
  linarith only [congrArg (fun z : ℝ=>b.eval (time s ρ)*(f.linear i:ℝ)*z) he]

abbrev Weights := List (ℕ×Blend)
def aggregate (I : Band) (pool : ℕ→Affine) (i : ℕ) : Weights → Cubic
  | []=>Cubic.zero
  | (n,b)::xs=>Cubic.add (I.stamp (pool n) b i) (aggregate I pool i xs)

variable [Fintype V] {pool : ℕ→Affine} {xs : Weights}
theorem eligible (h : I.matchSlab s=true) (tf : TriangleFree G)
    (hr : Holds s.support (density G w))
    (ok : ∀ i,Affine.Good tf w (pool i))
    (hp : (xs.all fun j=>j.2.test)=true) :
    0 ≤ expect tf w start8 (fun i=>(I.aggregate pool i xs).eval (time s (density G w))) := by
  induction xs with
  | nil=>simp [aggregate,Cubic.zero,Cubic.eval,expect,lawMean]
  | cons p xs ih=>
    obtain ⟨n,b⟩:=p
    simp only [List.all_cons,Bool.and_eq_true] at hp
    have ht:=coordinate (of_decide_eq_true h).2.2.1 hr
    have hn:=Blend.positive hp.1 ht.1 ht.2.1
    simp only [aggregate,Cubic.eval_add,fixed h hr]
    rw [expect_add,expect_mul]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn) (ok n)) (ih hp.2)
end Band

structure Coupon where
  bounds : Band
  num : ℕ
  den : ℕ
  weights : Band.Weights

namespace Coupon
def tests (d : Coupon) (pool : ℕ→Affine) (s : Slab) (x : Lanes.Term) :=
  d.bounds.matchSlab s &&
  decide (0<d.den) &&
  (d.weights.all fun p=>p.2.test) &&
  each 410 fun i=>Cubic.bounds
    (Cubic.scale d.num (d.bounds.aggregate pool i d.weights))
    (Cubic.scale d.den (Cubic.row s x i))

variable [Fintype V] {s : Slab} {x : Lanes.Term} {d : Coupon} {pool : ℕ→Affine}

theorem paid (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds s.support (density G w))
    (ok : ∀ i,Affine.Good tf w (pool i))
    (h : d.tests pool s x=true) : 0 ≤ valueAt s tf w x := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq,each_iff] at h
  obtain ⟨⟨⟨he,hd⟩,hp⟩,hy⟩:=h
  have ht:=coordinate (of_decide_eq_true he).2.2.1 hr
  have hh:=(of_decide_eq_true he).1
  let t:=time s (density G w)
  have hc : expect tf w start8 (fun i=>(d.num:ℝ)*(d.bounds.aggregate pool i d.weights).eval t) ≤
      expect tf w start8 (fun i=>(d.den:ℝ)*(2*nodeValue s x t i)) := by
    apply expect_mono tf start8 hw
    intro i hi
    rw [size8] at hi
    have hj:=Cubic.mono (hy i hi) ht.1 ht.2.1
    rw [Cubic.eval_scale,Cubic.eval_scale,Cubic.row_eval (of_decide_eq_true he).2.1] at hj
    exact hj
  rw [expect_mul,expect_mul,expect_mul] at hc
  have hn := (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d.num) (Band.eligible he tf hr ok hp)).trans hc
  apply from_read tf w hh
  have hm:=nonneg_of_mul_nonneg_right hn (by exact_mod_cast hd)
  have ha:=nonneg_of_mul_nonneg_right hm (by norm_num)
  rw [plain8] at ha
  exact ha
end Coupon

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Band.fixed
#print axioms L128.Bound23.Price.Projection.Band.eligible
#print axioms L128.Bound23.Price.Projection.Coupon.paid
