import Paths.Mean

namespace L128.Helpers
open Finset Paths
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] (K : Kernel V)
variable {f : V → V → V → ℝ} {h : V → V → ℝ}

theorem rot_cost (q : V → V → V → ℝ) :
    K.tr (fun x y z=>q x y z+q y z x+q z x y)=3*K.tr q := by
  rw [K.tr_add,K.tr_add]
  have h₁:=K.cycle q
  have h₂:=K.cycle (fun x y z=>q z x y)
  linarith only [h₁,h₂]

/-- Orient the mixed products consistently. There is no symmetry assumption on h. -/
theorem square (hrot : ∀ i j k, f i j k=f j k i) (hzero : ∀ i,K.av (h i)=0) :
    K.tr (fun i j k=>(f i j k-h i j-h j k-h k i)^2) =
     K.tr (fun i j k=>f i j k^2)+3*K.pair (fun i j=>h i j^2)-
     6*K.tr (fun i j k=>f i j k*h i j) := by
  let q:=fun i j k=>h i j^2 + 2*(h i j*h j k)-2*(f i j k*h i j)
  have he (i j k:V) : (f i j k-h i j-h j k-h k i)^2=
      f i j k^2+(q i j k+q j k i+q k i j) := by
    unfold q
    rw [← hrot j k i,←hrot i j k]
    ring
  have hz : K.tr (fun i j k=>h i j*h j k)=0 := by
    simp only [Kernel.tr,K.av_mul,hzero,mul_zero,K.av_const]
  have hp : K.tr (fun i j _=>h i j^2)=K.pair (fun i j=>h i j^2) := by
    simp only [Kernel.tr,K.av_const, Kernel.pair]
  simp only [he]
  rw [K.tr_add,rot_cost K]
  unfold q
  rw [K.tr_sub,K.tr_add,K.tr_mul,K.tr_mul,hz,hp]
  ring

def draws (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i=1) : Kernel V where
  w:=w
  W:=fun _ _=>0
  nn:=hw
  mass:=hs
  bounds:=fun _ _=>⟨le_rfl,zero_le_one⟩
  sym:=fun _ _=>rfl
  tf:=by intros;simp

/-- A three-cycle of centred tests. Finiteness is the only integrability condition. -/
theorem centered (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i=1)
    (hrot : ∀ i j k, f i j k=f j k i) (hzero : ∀ i, ∑ j,w j*h i j=0) :
    0 ≤ (∑ i,w i*∑ j,w j*∑ k,w k*f i j k^2)+3*(∑ i,w i*∑ j,w j*h i j^2)-
     6*(∑ i,w i*∑ j,w j*∑ k,w k*(f i j k*h i j)) := by
  let D:=draws w hw hs
  have he := square D hrot (h:=h) hzero
  exact le_trans (D.av_nonneg fun _=>D.av_nonneg fun _=>D.av_nonneg fun _=>sq_nonneg _)
    he.le

/-- A local condition on five ordered positions centres an oriented pair function. -/
theorem center_from_four (H : V → V → V → V → ℝ)
    (hm : ∀ a b c d,H a b c d+H b a c d+H c a b d+H d a b c=0) :
    K.av (fun a=>K.tr (H a))=0 := by
  let t:=fun q:V→V→V→V→ℝ=>K.av fun a=>K.tr (q a)
  have sh (q : V→V→V→V→ℝ) : t (fun a b c d=>q b a c d)=t q :=
    (K.swap (fun b a=>K.pair (q b a))).symm
  have hc : t (fun a b c d=>H c a b d)=t H := by
    refine Eq.trans ?_ (sh H)
    exact K.eq_av fun a=> (K.swap_left (fun b c d=>H b a c d)).symm
  have hd : t (fun a b c d=>H d a b c)=t H := by
    refine Eq.trans ?_ (sh H)
    exact K.eq_av fun a=>(K.cycle (fun b c d=>H b a c d)).symm
  have ht : t (fun a b c d=>H a b c d+H b a c d+H c a b d+H d a b c)=0 := by
    simp only [t,hm,Kernel.tr,K.av_const]
  have h₁:=sh H
  simp only [t,K.tr_add,K.av_add] at ht hc hd h₁
  linarith only [ht,hc,hd,h₁]

end
end L128.Helpers
#check L128.Helpers.square
#print axioms L128.Helpers.square
#check L128.Helpers.centered
#print axioms L128.Helpers.centered
#check L128.Helpers.center_from_four
#print axioms L128.Helpers.center_from_four
