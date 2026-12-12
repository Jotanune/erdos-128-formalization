import Projection.Settlement
import Projection.CheckedM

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

def tenTest (a : Affine) (f g x y : Ordinate) :=
  each 12172 fun i=>
    decide (1728*f i+5760*g i+x i+y i≤
      40320*(stack a.constant (readM i)+edgeSum a.linear (readM i)))

theorem tenLine [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    {a : Affine} {f g x y : Ordinate}
    (h : tenTest a f g x y=true)
    (hf : 0 ≤ expect tf w level10 (fun i=>(f i:ℝ)))
    (hg : 0 ≤ expect tf w level10 (fun i=>(g i:ℝ)))
    (hx : 0 ≤ expect tf w level10 (fun i=>(x i:ℝ)))
    (hy : 0 ≤ expect tf w level10 (fun i=>(y i:ℝ))) :
    Affine.Good tf w a := by
  let A:=fun i=>(a.constant i:ℝ)
  let B:=fun i=>(a.linear i:ℝ)
  have he : expect tf w level10 (fun i=>1728*(f i:ℝ)+5760*g i+x i+y i) ≤
      expect tf w level10 (fun i=>40320*(charges A (fun _=>1) (M i)+
        charges B byEdge (M i))) := by
    apply expect_mono tf level10 hw
    intro i hi
    rw [size10] at hi
    dsimp only [A,B]
    rw [←stack_cast,←edgeSum_cast,←memoM i (Nat.zero_le _) hi]
    have hm:=of_decide_eq_true (each_iff.mp h i hi)
    exact_mod_cast hm
  simp only [expect_add,expect_mul,meanM tf hw,meanME tf hw] at he
  change 0 ≤ expect tf w start8 (fun i=>A i+density G w*B i)
  rw [expect_add,expect_mul]
  linarith only [hf,hg,hx,hy,he]

structure PairLines where
  west : Affine
  central : Affine
namespace PairLines
def voucher10 (i : ℕ) : Coupon :=
  if i=3027 then ⟨⟨261700,295000⟩,1,800,[(0,⟨2,1,0⟩)]⟩
  else if i=3028 then ⟨⟨261700,295000⟩,1,800,[(0,⟨0,1,2⟩)]⟩
  else ⟨⟨295000,314214⟩,1,32,[(0,⟨1,1,1⟩)]⟩

def tenUse (p : PairLines) (s : Slab) (x : Lanes.Term) :=
  if x.ident=50 then
    decide (s.support.hi≤3197/10000) &&
    (voucher10 x.ident).tests (fun _=>p.central) s x
  else
    decide (s.support.hi≤59/200) &&
    (voucher10 x.ident).tests (fun _=>p.west) s x

theorem paid {d : PairLines} (h : checks .ten d.tenUse=true)
    (hc : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V→ℝ},
      ∀ (tf : TriangleFree G) (_hw : Normalized w) (_ce : NoCheapHalf G w (23/1000))
      (_hr : density G w≤3197/10000),Affine.Good tf w d.central)
    (hw' : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V→ℝ},
      ∀ (tf : TriangleFree G) (_hw : Normalized w) (_ce : NoCheapHalf G w (23/1000))
      (_hr : density G w≤59/200),Affine.Good tf w d.west)
    {p : Program} (hp : p∈programs) : Paid.{u} p.slab (p.rows.filter (tagged .ten p.slab)) := by
  intro V _ G w tf hw ce hr x hx
  have he:=extracted h hp hx
  unfold tenUse at he
  split_ifs at he
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    have hv : (p.slab.support.hi:ℝ)≤((3197/10000:ℚ):ℝ) := by exact_mod_cast he.1
    push_cast at hv
    have hu : density G w≤3197/10000 := hr.2.trans hv
    exact Coupon.paid tf hw hr (fun _=>hc tf hw ce hu) he.2
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    have hv : (p.slab.support.hi:ℝ)≤((59/200:ℚ):ℝ) := by exact_mod_cast he.1
    push_cast at hv
    have hu : density G w≤59/200 := hr.2.trans hv
    exact Coupon.paid tf hw hr (fun _=>hw' tf hw ce hu) he.2
end PairLines

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.tenLine
#print axioms L128.Bound23.Price.Projection.PairLines.paid
