import Paths.Independent

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem tr_draw (f : ι → ι → ι → ι → ℝ) :
    K.tr (fun i j k=>K.av (f i j k))=K.av (fun a=>K.tr (fun i j k=>f i j k a)) := by
  calc
    _ = K.av (fun i=>K.av (fun j=>K.av (fun a=>K.av (fun k=>f i j k a)))) :=
      K.eq_av fun i=>K.eq_av fun j=>K.swap (f i j)
    _ = K.av (fun i=>K.av (fun a=>K.av (fun j=>K.av (fun k=>f i j k a)))) :=
      K.eq_av fun i=>K.swap (fun j a=>K.av (fun k=>f i j k a))
    _ = _ := K.swap (fun i a=>K.av (fun j=>K.av (fun k=>f i j k a)))

theorem tr_T (f : ι → ι → ι → ℝ) :
    K.tr (fun i j k=>f i j k*K.T i j k)=
    K.av (fun a=> K.tr (fun i j k=>f i j k*K.W a i*K.W a j*K.W a k)) := by
  rw [←K.tr_draw (fun i j k a=>f i j k*K.W a i*K.W a j*K.W a k)]
  apply K.eq_tr
  intro i j k
  dsimp only [T]
  rw [←K.av_mul]
  apply K.eq_av
  intro a
  dsimp only
  rw [K.sym a i,K.sym a j,K.sym a k]
  ring

theorem drop_T (f : ι → ι → ι → ℝ) :
    K.empty (fun i j k=>f i j k*K.T i j k) =
    K.tr (fun i j k=>f i j k*K.T i j k) := by
  apply K.eq_tr
  intro i j k
  dsimp only
  have h₁ : K.W i k*K.T i j k=0 := by rw [K.T_right,K.T_edge]
  have h₂ : K.W j k*K.T i j k=0 := by rw [K.T_sym i j,K.T_right j i,K.T_edge]
  linear_combination
    -f i j k*(1-K.W i k)*(1-K.W j k)*K.T_edge i j k -
    f i j k*(1-K.W j k)*h₁ - f i j k*h₂

theorem idT : K.empty (fun i j k=>K.d i*K.T i j k)=K.b := by
  rw [K.drop_T (fun i _ _=>K.d i),K.tr_T (fun i _ _=>K.d i)]
  apply K.eq_av
  intro a
  dsimp only [tr,e,d]
  simp only [K.av_mul,K.av_mul']
  rw [show K.av (fun i=>K.av (K.W i)*K.W a i)=K.av (fun i=>K.W a i*K.av (K.W i)) from
    K.eq_av (fun i=>mul_comm _ _)]
  ring

theorem ipT : K.empty (fun i j k=>K.p i j*K.T i j k)=K.m := by
  rw [K.drop_T (fun i j _=>K.p i j),K.tr_T (fun i j _=>K.p i j),←K.mark_two]
  simp only [tr,K.av_mul,K.av_mul',d]
  exact K.eq_av fun _=>mul_comm _ _

theorem iTT : K.empty (fun i j k=>K.T i j k^2)=K.w₃ := by
  simp only [pow_two,K.drop_T K.T,K.tr_T K.T]
  apply K.eq_av
  intro a
  dsimp only
  have h : K.tr (fun i j k=>K.T i j k*K.W a i*K.W a j*K.W a k)=
      K.tr (fun i j k=>K.W a i*K.W a j*K.W a k*K.T i j k) := by
    apply K.eq_tr
    intro i j k
    ring
  rw [h,K.tr_T (fun i j k=>K.W a i*K.W a j*K.W a k)]
  apply K.eq_av
  intro b
  dsimp only
  calc
    _ = K.tr (fun i j k=>(K.W a i*K.W b i)*(K.W a j*K.W b j)*(K.W a k*K.W b k)) := by
      apply K.eq_tr
      intro i j k
      ring
    _ = _ := by
      simp only [tr,p,K.av_mul,K.av_mul']
      ring

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.tr_T
#print axioms L128.Paths.Kernel.drop_T
#print axioms L128.Paths.Kernel.idT
#print axioms L128.Paths.Kernel.ipT
#print axioms L128.Paths.Kernel.iTT
