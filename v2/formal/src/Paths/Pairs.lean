import Mathlib.Tactic.LinearCombination
import Paths.Mean

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem left (u : ι → ℝ) : K.pair (fun i _=>u i)=K.av u := by simp only [pair,K.av_const]
theorem right (u : ι → ℝ) : K.pair (fun _ j=>u j)=K.av u := by simp only [pair,K.av_const]
theorem prod (u v : ι → ℝ) : K.pair (fun i j=>u i*v j)=K.av u*K.av v := by
  simp only [pair,K.av_mul,K.av_mul']

theorem W_left (u : ι → ℝ) :
    K.pair (fun i j=>K.W i j*u i)=K.av (fun i=>K.d i*u i) := by
  simp only [pair,K.av_mul',d]
theorem W_right (u : ι → ℝ) :
    K.pair (fun i j=>K.W i j*u j)=K.av (fun j=>K.d j*u j) := by
  rw [K.swap_pair]
  simp only [pair,K.av_mul',K.average_col]

theorem W_d (u : ι → ℝ) :
    K.pair (fun i j=>K.W i j*K.d j*u i)=K.av (fun i=>K.e i*u i) := by
  simp only [pair,K.av_mul',e]
theorem P_left (u : ι → ℝ) :
    K.pair (fun i j=>K.p i j*u i)=K.av (fun i=>K.e i*u i) := by
  simp only [pair,K.av_mul',K.avg_p]
theorem P_right (u : ι → ℝ) :
    K.pair (fun i j=>K.p i j*u j)=K.av (fun j=>K.e j*u j) := by
  rw [K.swap_pair,←K.P_left u]
  apply K.eq_pair
  intro i j
  rw [K.p_sym j i]

theorem use_p (f g : ι → ℝ) :
    K.pair (fun i j=>K.p i j*f i*g j) =
    K.av (fun a=>K.av (fun i=>K.W a i*f i)*K.av (fun j=>K.W a j*g j)) := by
  have P : K.pair (fun i j=>K.p i j*f i*g j)=
      K.tr (fun i j a => (K.W a i*f i)*(K.W a j*g j)) := by
    apply K.eq_av
    intro i
    apply K.eq_av
    intro j
    dsimp only [p]
    rw [← K.av_mul',← K.av_mul']
    apply K.eq_av
    intro a
    rw [K.sym a i,K.sym a j]
    ring
  rw [P,K.swap_right,K.swap_left]
  simp only [tr,K.av_mul,K.av_mul']

theorem P_dd : K.pair (fun i j=>K.p i j*K.d i*K.d j)=K.c := by
  rw [K.use_p]
  simp only [c,e,pow_two]

theorem triangle_vanish (i j k : ι) :
    K.W i j*K.W i k*K.W j k=0 := by rw [mul_assoc,K.tf]

theorem Wp (u : ι → ι → ℝ) :
    K.pair (fun i j=>K.W i j*K.p i j*u i j)=0 := by
  simp only [K.p_edge,zero_mul,pair,K.av_const]

theorem edge_reduce (f : ι → ι → ℝ) :
    K.edge (fun i j _=>f i j) =
    K.pair (fun i j=>K.d j*f i j) -
    K.pair (fun i j=>K.W i j*K.d j*f i j) -
    K.pair (fun i j=>K.p i j*f i j) := by
  rw [←K.pair_sub,←K.pair_sub]
  apply K.eq_av
  intro i
  apply K.eq_av
  intro j
  have eq : K.d j*f i j-K.W i j*K.d j*f i j-K.p i j*f i j =
      (1-K.W i j)*(K.d j-K.p i j)*f i j := by
    linear_combination - f i j * K.p_edge i j
  dsimp only
  rw [eq]
  unfold d p
  rw [← K.av_sub,← K.av_mul,← K.av_mul']
  apply K.eq_av
  intro k
  ring

theorem ends_reduce (f : ι → ι → ℝ) :
    K.edge (fun _ j k=>f j k) =
    K.pair (fun j k=>K.W j k*f j k) -
    K.pair (fun j k=>K.W j k*K.d j*f j k) -
    K.pair (fun j k=>K.W j k*K.d k*f j k) := by
  unfold edge
  rw [K.cycle,← K.pair_sub,← K.pair_sub]
  apply K.eq_av
  intro j
  apply K.eq_av
  intro k
  have eq : K.W j k*f j k-K.W j k*K.d j*f j k-K.W j k*K.d k*f j k =
      K.W j k*(1-K.d j-K.d k+K.p j k)*f j k := by
    linear_combination - f j k * K.p_edge j k
  dsimp only
  rw [eq]
  have cost : 1-K.d j-K.d k+K.p j k=K.av (fun i=>(1-K.W i j)*(1-K.W i k)) := by
    calc
      _=K.av (fun i=>1-K.W j i-K.W k i+K.W j i*K.W k i) := by
        simp only [K.av_add,K.av_sub,K.av_const,d,p]
      _=_ := by
        apply K.eq_av
        intro i
        rw [K.sym i j,K.sym i k]
        ring
  rw [cost,← K.av_mul,← K.av_mul']
  apply K.eq_av
  intro i
  ring

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.P_dd
#print axioms L128.Paths.Kernel.edge_reduce
#print axioms L128.Paths.Kernel.ends_reduce
