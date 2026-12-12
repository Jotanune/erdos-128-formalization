import Helpers.Cyclic

namespace L128.Helpers
open Finset
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Paths
variable {V : Type*} [Fintype V]
abbrev Five (V : Type*) := V → V → V → V → V → ℝ
abbrev Eight (V : Type*) := V → V → V → V → V → V → V → V → ℝ

def avg8 (K : Kernel V) (q : Eight V) : ℝ :=
  K.av fun x=>K.av fun y=>K.av fun z=>K.av fun u=>K.av fun v=>
    K.av fun r=>K.av fun s=>K.av fun t=>q x y z u v r s t

/-- There are eight independent positions. The first product ignores the last draw. -/
def joint (F H : Five V) : Eight V := fun x y z u v r s t=>
  F x y z u v*F x y z r s + 3*(H x y z u v*H x y r s t)
    - 6*(F x y z u v*H x y r s t)

theorem tr_product (K : Kernel V) (F H : Five V) :
    avg8 K (joint F H) =
      K.tr (fun x y z=>(K.pair (F x y z))^2) + 3*K.pair (fun x y=>(K.tr (H x y))^2)
      - 6*K.tr (fun x y z=>K.pair (F x y z)*K.tr (H x y)) := by
  simp only [avg8,joint,Kernel.tr,Kernel.pair,K.av_sub,K.av_add,K.av_const,K.av_mul,
    K.av_mul',sq]

theorem eight_square (K : Kernel V) (F H : Five V)
    (rot : ∀ x y z u v, F x y z u v=F y z x u v)
    (zero : ∀ x a b c d,H x a b c d+H x b a c d+H x c a b d+H x d a b c=0) :
    avg8 K (joint F H) =
    K.tr (fun x y z=>(K.pair (F x y z)-K.tr (H x y)-K.tr (H y z)-K.tr (H z x))^2) := by
  have eqF (x y z : V) : K.pair (F x y z)=K.pair (F y z x) :=
    congrArg K.pair (funext fun u=>funext fun v=>rot x y z u v)
  have hc (x : V) := center_from_four K (H x) (zero x)
  rw [tr_product]
  exact (square K (f:=fun x y z=>K.pair (F x y z)) (h:=fun x y=>K.tr (H x y)) eqF hc).symm

/-- Any law of the draws is allowed. No restriction is placed on the support of the
five-place functions apart from their two pointwise identities, also on coincidences. -/
theorem eight (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i=1)
    (F H : Five V) (rot : ∀ x y z u v, F x y z u v=F y z x u v)
    (zero : ∀ x a b c d,H x a b c d+H x b a c d+H x c a b d+H x d a b c=0) :
    0 ≤ avg8 (draws w hw hs) (joint F H) := by
  rw [eight_square _ F H rot zero]
  exact Kernel.av_nonneg _ fun _=>Kernel.av_nonneg _ fun _=>
    Kernel.av_nonneg _ fun _=>sq_nonneg _

end
end L128.Helpers
#check L128.Helpers.tr_product
#print axioms L128.Helpers.tr_product
#check L128.Helpers.eight_square
#print axioms L128.Helpers.eight_square
#check L128.Helpers.eight
#print axioms L128.Helpers.eight
