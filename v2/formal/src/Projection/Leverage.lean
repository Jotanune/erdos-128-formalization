import Projection.Promissory

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal
namespace Nine

def anchor (f g : Ordinate) : Affine :=
  ⟨fun i=>3197*f i-2950*g i,fun i=>10000*(g i-f i)⟩
def pair (p q : Ordinate) (i : ℕ) : Blend :=
  let x:=stack p (readD i)
  let y:=stack q (readD i)
  ⟨2*x,x+y,2*y⟩
def stress (p q : Ordinate) (i : ℕ) : Blend :=
  let l:=stack p (readF i)
  let h:=stack q (readF i)
  let a:=edgeSum p (readF i)
  let b:=edgeSum q (readF i)
  ⟨2*(2950*l-10000*a),3197*l-10000*a+(2950*h-10000*b),2*(3197*h-10000*b)⟩

theorem stress_eval (p q : Ordinate) (i : ℕ) (ρ : ℝ) :
    (stress p q i).eval (Sale.time ρ)=
      (2*(1-Sale.time ρ))*(10000*ρ*(stack p (readF i):ℝ)-10000*edgeSum p (readF i))+
      (2*Sale.time ρ)*(10000*ρ*(stack q (readF i):ℝ)-10000*edgeSum q (readF i)) := by
  simp only [stress,Blend.eval,Sale.time]
  push_cast
  ring

theorem pair_eval (p q : Ordinate) (i : ℕ) (t : ℝ) :
    (pair p q i).eval t=2*(1-t)*stack p (readD i)+2*t*stack q (readD i) := by
  simp only [pair,Blend.eval];push_cast;ring

variable [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
include hw

theorem edge_cancel (p : Ordinate) :
    expect tf w level9
     (fun i=>10000*density G w*(stack p (readF i):ℝ)-10000*edgeSum p (readF i))=0 := by
  let a:=fun i=>(p i:ℝ)
  have he : expect tf w level9
      (fun i=>10000*density G w*(stack p (readF i):ℝ)-10000*edgeSum p (readF i))=
      expect tf w level9
      (fun i=>10000*density G w*charges a (fun _=>1) (F i)-10000*charges a byEdge (F i)) := by
    apply expect_eq
    intro i hi
    rw [size9] at hi
    rw [memoF i (Nat.zero_le _) hi,stack_cast,edgeSum_cast]
  have hc:=erase_two (D:=decode7) tf hw level9 a (fun _=>1) design711
  rw [lawMean_const (Flags.product_normalized hw hw)] at hc
  norm_num at hc
  have hc' : expect tf w level9 (fun i=>charges a (fun _=>1) (F i)) =
      72*marginal 7 decode7 G w a := hc
  rw [he,expect_sub,expect_mul,expect_mul,meanF tf hw,hc']
  ring

theorem no_stress (p q : Ordinate) :
    expect tf w level9 (fun i=>(stress p q i).eval (Sale.time (density G w)))=0 := by
  simp only [stress_eval]
  rw [expect_add,expect_mul,expect_mul,edge_cancel tf hw,edge_cancel tf hw]
  ring

theorem lower (p : Ordinate) :
    expect tf w level9 (fun i=>(stack p (readD i):ℝ))=
    9*expect tf w start8 (fun i=>(p i:ℝ)) := by
  rw [←meanD tf hw]
  apply expect_eq
  intro i hi
  rw [size9] at hi
  rw [memoD i (Nat.zero_le _) hi,stack_cast]

theorem compound (p q : Ordinate) :
    247*expect tf w level9 (fun i=>(pair p q i).eval (Sale.time (density G w)))=
    18*expect tf w start8 ((anchor p q).value (density G w)) := by
  simp only [pair_eval]
  rw [expect_add,expect_mul,expect_mul,lower tf hw,lower tf hw]
  unfold Affine.value
  simp only [anchor,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    expect_add,expect_mul,expect_sub,Sale.time]
  ring

end Nine

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Nine.stress_eval
#print axioms L128.Bound23.Price.Projection.Nine.pair_eval
#print axioms L128.Bound23.Price.Projection.Nine.edge_cancel
#print axioms L128.Bound23.Price.Projection.Nine.no_stress
#print axioms L128.Bound23.Price.Projection.Nine.lower
#print axioms L128.Bound23.Price.Projection.Nine.compound
