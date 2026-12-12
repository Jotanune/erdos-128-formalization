import Paths.EdgeMixed

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem star_factor (f g : ι → ι → ℝ) :
    K.star (fun i j k=>f i j*g i k) =
    K.av (fun i=>K.av (fun j=>(1-K.W i j)*f i j)*K.av (fun k=>(1-K.W i k)*g i k)) := by
  apply K.eq_av
  intro i
  dsimp only
  rw [←K.prod]
  apply K.eq_pair
  intro j k
  ring

theorem star_reduce (f : ι → ι → ℝ) :
    K.star (fun i j _=>f i j)=K.pair (fun i j=> (1-K.W i j)*f i j*(1-K.d i)) := by
  have h := K.star_factor f (fun _ _=>1)
  simp only [mul_one,K.av_sub,K.av_const] at h
  rw [h]
  simp only [pair,d,K.av_mul']

theorem star_p (i : ι) : K.av (fun j=>(1-K.W i j)*K.p i j)=K.e i := by
  rw [←K.avg_p i]
  apply K.eq_av
  intro j
  dsimp only
  linear_combination -K.p_edge i j

theorem star_d (i : ι) : K.av (fun j=>(1-K.W i j)*K.d j)=K.r-K.e i := by
  simp only [sub_mul,one_mul,K.av_sub,e,r]

theorem ii : K.empty (fun i _ _=>K.d i^2)=K.x-2*K.y-K.r*K.x+K.a+2*K.b := by
  rw [K.identity,K.star_reduce (fun i _=>K.d i^2),K.eii]
  have h : K.pair (fun i j=>(1-K.W i j)*K.d i^2*(1-K.d i)) = K.x-2*K.y+K.a := by
    unfold x y a pair
    rw [←K.av_mul,←K.av_sub,←K.av_add]
    apply K.eq_av
    intro i
    dsimp only
    rw [K.av_mul',K.av_mul',K.av_sub,K.av_const]
    unfold d
    ring
  rw [h]
  ring

theorem ijk : K.empty (fun _ j k=>K.d j*K.d k)=K.r^2-K.z-2*K.r*K.x+2*K.b+K.c := by
  rw [K.identity,K.ejk,K.star_factor (fun _ j=>K.d j) (fun _ k=>K.d k)]
  simp only [K.star_d]
  have h : K.av (fun i=>(K.r-K.e i)*(K.r-K.e i))=K.r^2-2*K.r*K.x+K.c := by
    unfold c
    rw [←K.avg_e,←K.av_mul,←K.av_const (K.r^2),←K.av_sub,←K.av_add]
    apply K.eq_av
    intro i
    ring
  rw [h]
  ring

theorem iip : K.empty (fun i j _=>K.d i*K.p i j)=K.z-K.b-K.c+K.m := by
  rw [K.identity,K.eip,K.star_reduce (fun i j=>K.d i*K.p i j)]
  have h : K.pair (fun i j=>(1-K.W i j)*(K.d i*K.p i j)*(1-K.d i)) = K.z-K.b := by
    rw [←K.pd,←K.pd₂,←K.pair_sub]
    apply K.eq_pair
    intro i j
    dsimp only
    linear_combination -K.d i*(1-K.d i)*K.p_edge i j
  rw [h]
  ring

theorem ikp : K.empty (fun i j k=>K.d k*K.p i j)=K.r*K.x-2*K.c+K.m := by
  rw [K.identity,K.ekp]
  have h : K.star (fun i j k=>K.d k*K.p i j)=K.r*K.x-K.c := by
    rw [show (fun i j k=>K.d k*K.p i j)=(fun i j k=>K.p i j*K.d k) by
           funext i j k;exact mul_comm _ _, K.star_factor K.p (fun _ k=>K.d k)]
    simp only [K.star_p,K.star_d]
    unfold c
    rw [←K.avg_e,←K.av_mul,←K.av_sub]
    apply K.eq_av
    intro i
    ring
  rw [h]
  ring

theorem ipp : K.empty (fun i j _=>K.p i j^2)=K.u-2*K.m+K.w₃ := by
  rw [K.identity,K.epp,K.star_reduce (fun i j=>K.p i j^2)]
  have h : K.pair (fun i j=>(1-K.W i j)*K.p i j^2*(1-K.d i))=K.u-K.m := by
    unfold u m
    rw [←K.pair_sub]
    apply K.eq_pair
    intro i j
    dsimp only
    linear_combination -K.p i j*(1-K.d i)*K.p_edge i j
  rw [h]
  ring

theorem ipq : K.empty (fun i j k=>K.p i j*K.p i k)=K.c-K.pent := by
  rw [K.identity,K.epq,K.star_factor K.p K.p]
  simp only [K.star_p,c,pow_two]

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.ii
#print axioms L128.Paths.Kernel.ijk
#print axioms L128.Paths.Kernel.iip
#print axioms L128.Paths.Kernel.ikp
#print axioms L128.Paths.Kernel.ipp
#print axioms L128.Paths.Kernel.ipq
