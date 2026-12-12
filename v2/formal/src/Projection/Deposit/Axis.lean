import Projection.Deposit.Basis
import Curve.Main

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Curve.Reserve
def simple (p : Poly) : Form := [(0,0,p)]
def squareForm (a b c : Poly) : Form := [(0,0,a),(0,1,b),(1,1,c)]

structure Axis where
  one : Poly
  rho : Poly
  u : Poly
  h : Poly
  l : Poly

def Axis.hr (a : Axis) := a.h-scale (46/1000) (squared a.one)
def Axis.lr (a : Axis) := a.l-scale (46/1000) (squared a.one)
def Axis.heavy (a : Axis) := a.hr-scale (92/1000) (a.one*a.u)
def Axis.light (a : Axis) := a.lr+(a.rho-scale (92/1000) a.one)*a.u
def Axis.tax (a : Axis) (b : Bool) (k : ℚ) :=
  (if b then a.heavy else a.light)-scale k (squared a.u)
def Axis.ratio (a : Axis) (b : Bool) (k : ℚ) :=
  let c:=92/1000/(1+k)
  let d:=scale (92/1000-c) (a.one-a.u)
  squareForm (a.tax b c) (scale (-2) (d*a.u)) (d*(a.one+scale k a.u))
def Axis.free (a : Axis) (m : Poly) :=
  squareForm a.hr (scale (-(92/1000)) (a.u*a.one)) (scale (46/1000) (a.u*m))
def Axis.marked (a : Axis) (m v : Poly) (alt : Bool) : Form :=
  let B:=m+a.u
  let d:=a.u*v
  [(0,0,a.hr),(0,1,scale (-(92/1000)) a.u),(1,1,scale (46/1000) (a.u*m)),
   (2,2,d*B),(2,0,scale (-2) d),(2,3,scale (-2) d),
   (3,3,if alt then scale (15/8) (a.u*B)+v else a.u*B+scale 7 v)]
def Axis.schur (a : Axis) (m v c : Poly) (b : Bool) :=
  let B:=m+a.u
  let T:=if b then m*B*a.hr-scale (46/1000) (a.u*B)-m*a.u*v
          else squared B*a.lr + scale 2 (a.u*B*c)+squared a.u*v
  squareForm T (scale (-2) (a.u*m*v)) (squared B*(a.u*m+v))
def Axis.leftover (a : Axis) (k : ℚ) :=
  let d:=a.u*(a.tax true (21/250))
  squareForm (a.tax false k) (scale (-2) d) (d*(a.one+a.u))
def Axis.quota (a : Axis) (m v c : Poly) (b : Bool) (γ : ℚ) :=
  let B:=m+a.u
  let T:=(if b then a.hr else a.lr+scale (2/5) a.u) + scale γ (squared a.u)
  let J:=(if b then a.h+v else scale (2/5) B-scale 2 c)+scale γ (a.u*m)
  squareForm T (scale (-2) (a.u*J)) (a.u*J*B)

structure Attached (x : Assignment) (a : Axis) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (w I D : V→ℝ) (u : ℝ) : Prop where
  scope : Scope G w
  sel : Curve.SelectionLaw G
  split : Split w I D u
  pos : 0≤u
  one : value x a.one=1
  rho : value x a.rho=density G w
  y : value x a.u=u
  h : value x a.h=density G D
  l : value x a.l=density G I

variable {x : Assignment} {a : Axis} {p q r : Poly}
theorem simple_valid (hp : 0≤value x p) : Valid x (simple p) := by
  intro f
  simp only [simple,bilinear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact mul_nonneg hp (mul_self_nonneg _)
theorem two_valid (hp : ∀ f t : ℝ,0≤value x p*f^2+value x q*f*t+value x r*t^2) :
    Valid x (squareForm p q r) := by
  intro f
  simp only [squareForm,bilinear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  linarith only [hp (f 0) (f 1)]

namespace Attached
variable [Fintype V] {I D : V→ℝ} {u : ℝ} (h : Attached x a G w I D u)
include h
theorem le : u≤1 := by
  have hn : 0≤∑ v,I v := Finset.sum_nonneg fun i _=>(h.split.bought i).1
  linarith only [hn,h.split.mass]
theorem hr : value x a.hr=density G D-2*(23/1000) := by
  rw [Axis.hr,value_sub,h.h,value_scale,value_squared,h.one];norm_num
theorem lr : value x a.lr=density G I-2*(23/1000) := by
  rw [Axis.lr,value_sub,h.l,value_scale,value_squared,h.one];norm_num
theorem heavy : value x a.heavy=Curve.heavyGap G D u := by
  rw [Axis.heavy,value_sub,h.hr,value_scale,value_mul,h.one,h.y]
  norm_num [Curve.heavyGap]
theorem light : value x a.light=Curve.lightGap G w I u := by
  rw [Axis.light,value_add,h.lr,value_mul,value_sub,h.rho,value_scale,h.one,h.y]
  norm_num [Curve.lightGap]
end Attached

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.simple_valid
#print axioms L128.Bound23.Price.Projection.Deposit.two_valid
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.le
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.hr
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.lr
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.heavy
#print axioms L128.Bound23.Price.Projection.Deposit.Attached.light
