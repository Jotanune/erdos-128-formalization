import Paths.Cycles

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


def Regular := ∀ i, 0<K.w i → K.d i=K.r
def SharpPath (t : ℝ) :=
  K.z-K.u+gain K.r*K.V+K.J/100=curve t*K.x
def SharpCycle (t : ℝ) :=
  K.u=(K.r-curve t)*K.r^2

theorem regular_e (hr : Regular K) (i : ι) : K.e i=K.d i*K.r := by
  refine Eq.trans (K.supported_eq (h:=fun j=>K.W i j*K.r) ?_) (K.av_mul' _ _)
  intro j hj
  dsimp only
  rw [hr j hj]

theorem regular_moments (hr : Regular K) :
    K.x=K.r^2 ∧ K.y=K.r^3 ∧ K.z=K.r^3 ∧ K.J=0 ∧ K.V=0 := by
  have hx : K.x=K.r^2 := by
    refine Eq.trans (K.supported_eq (h:=fun _=>K.r^2) ?_) (K.av_const _)
    intro i hi
    dsimp only
    rw [hr i hi]
  have hy : K.y=K.r^3 := by
    refine Eq.trans (K.supported_eq (h:=fun _=>K.r^3) ?_) (K.av_const _)
    intro i hi
    dsimp only
    rw [hr i hi]
  have hz : K.z=K.r^3 := by
    refine Eq.trans (K.supported_eq (h:=fun _=>K.r^3) ?_) (K.av_const _)
    intro i hi
    dsimp only
    rw [regular_e K hr,hr i hi]
    ring
  exact ⟨hx,hy,hz,by rw [Kernel.J,hy,hz,sub_self],by rw [Kernel.V,hx,sub_self]⟩

theorem sharp_regular {t : ℝ} (h : Band K.r t) (hs : SharpPath K t) : Regular K := by
  obtain ⟨b,hu,hb⟩ := reward_cases h
  have hh:= residual_control K h hu
  rw [hb,show curve t*K.x= _ from (show K.z-K.u+gain K.r*K.V+K.J/100 = _ from hs).symm,
    sub_self,mul_zero] at hh
  have hv : residual K (setup b) t=0 := by
    apply le_antisymm _ (remainder_nn K h hu)
    linarith only [hh,eSym_nn K (t:=t) b,eAnti_nn K b h]
  have he : K.av (form K b t)=0 := by rw [centered K b h,hv,mul_zero]
  intro i hi
  have hn : ∀ i, 0 ≤ form K b t i := fun _=>(form_property (signs hu) _ _ _).1
  have hf := K.vanish hn he hi
  exact sub_eq_zero.mp ((form_property (signs hu) _ _ _).2 hf).1

theorem cycle_regular {t : ℝ} (h : Band K.r t) (hs : SharpCycle K t) : Regular K := by
  have hv := (absolute K h).2 hs
  intro i hi
  have he:= K.vanish (f:=fun i=>(K.d i-K.r)^2) (fun _=>sq_nonneg _) (K.V_eq.trans hv) hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem equivalence {t : ℝ} (h : Band K.r t) : SharpPath K t ↔ SharpCycle K t := by
  have eq (hr : Regular K) : SharpPath K t ↔ SharpCycle K t := by
    obtain ⟨hx,_,hz,hj,hv⟩:=regular_moments K hr
    unfold SharpPath SharpCycle
    rw [hx,hz,hv,hj]
    constructor <;> intro H <;> linarith only [H]
  exact ⟨fun hs=>(eq (sharp_regular K h hs)).mp hs,
    fun hs=>(eq (cycle_regular K h hs)).mpr hs⟩

theorem pointwise {f : ι → ι → ι → ℝ} (he : K.edge (fun i j k=>f i j k^2)=0)
    {i j k : ι} (hi : 0<K.w i) (hj : 0<K.w j) (hk : 0<K.w k)
    (hij : K.W i j<1) (hik : K.W i k<1) (he' : 0<K.W j k) : f i j k=0 := by
  let g := fun i j k=>(1-K.W i j)*(1-K.W i k)*K.W j k*f i j k^2
  have hg (i j k : ι) : 0 ≤ g i j k :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (K.bounds i j).2) (sub_nonneg.mpr
      (K.bounds i k).2)) (K.bounds j k).1) (sq_nonneg _)
  have hc : K.av (fun j=>K.av (g i j))=0 :=
    K.vanish (f:=fun i=>K.av (fun j=>K.av (g i j))) (fun i=>K.av_nonneg fun j=>K.av_nonneg (hg i j)) he hi
  have ha := K.vanish (f:=fun j=>K.av (g i j)) (fun j=>K.av_nonneg (hg i j)) hc hj
  have hb:=K.vanish (hg i j) ha hk
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hb).resolve_left
    (mul_pos (mul_pos (sub_pos.mpr hij) (sub_pos.mpr hik)) he').ne')

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.equivalence
#print axioms L128.Paths.Plan.sharp_regular
#print axioms L128.Paths.Plan.pointwise
