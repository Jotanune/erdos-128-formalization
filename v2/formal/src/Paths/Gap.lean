import Paths.ETable

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem cub_avg : K.pair (fun i j=>K.d i ^ 2 * K.d j*K.W i j) = K.b := by
  have h : K.av (fun i=>K.e i*K.d i^2)=K.b := K.eq_av fun i=>mul_comm _ _
  rw [←h,←K.W_d]
  apply K.eq_pair
  intro i j
  ring

theorem cube : K.pair (fun i j=>K.d i ^ 3 * K.W i j)=K.a := by
  rw [show (fun i j=>K.d i^3*K.W i j)=(fun i j=>K.W i j*K.d i^3) by
           funext i j;exact mul_comm _ _, K.W_left]
  apply K.eq_av
  intro i
  ring

theorem gap_u (s : ℝ) :
    K.gap (fun i j=>K.d i*(K.p i j-s*K.d i)^2) =
    K.m-2*s*K.b+s^2*(K.y-K.a) := by
  have h : K.pair (fun i _=>K.d i^3)=K.y := K.left _
  rw [←K.pd₂,←h,←K.cube]
  unfold m gap
  rw [←K.pair_sub,←K.pair_mul,←K.pair_mul,←K.pair_sub,←K.pair_add]
  apply K.eq_pair
  intro i j
  dsimp only
  linear_combination -(K.d i*K.p i j-2*s*K.d i^2)*K.p_edge i j

theorem gap_v (s : ℝ) :
    K.gap (fun i j=>(K.d i-K.p i j)*(K.p i j-s*K.d i)^2) =
    K.m-K.w₃-2*s*(K.b-K.m)+s^2*(K.y-K.a-K.b) := by
  have h : K.gap (fun i j=>K.p i j*(K.p i j-s*K.d i)^2)=
      K.w₃-2*s*K.m+s^2*K.b := by
    rw [←K.pd₂]
    unfold gap w₃ m
    rw [←K.pair_mul,←K.pair_sub,←K.pair_mul,←K.pair_add]
    apply K.eq_pair
    intro i j
    dsimp only
    linear_combination -(K.p i j-s*K.d i)^2*K.p_edge i j
  simp only [sub_mul,K.gap_sub,K.gap_u,h]
  ring

theorem gap_delta (s : ℝ) :
    K.gap (fun i j=>(K.d j-K.d i)*(K.p i j-s*K.d i)^2) =
    2*s*(K.b-K.c)+s^2*(K.r*K.x-K.b-K.y+K.a) := by
  have h : K.gap (fun i j=>K.d j*(K.p i j-s*K.d i)^2)=
      K.m-2*s*K.c+s^2*(K.r*K.x-K.b) := by
    have h₀ : K.pair (fun i j=>K.d i^2*K.d j)=K.r*K.x := (K.prod _ _).trans (mul_comm _ _)
    rw [←K.mit,←K.P_dd,←K.cub_avg,←h₀]
    unfold gap
    rw [←K.pair_sub,←K.pair_mul,←K.pair_mul,←K.pair_sub,←K.pair_add]
    apply K.eq_pair
    intro i j
    dsimp only
    linear_combination -(K.d j*K.p i j-2*s*K.d i*K.d j)*K.p_edge i j
  simp only [sub_mul,K.gap_sub,K.gap_u,h]
  ring

def U (s : ℝ) := K.m-2*s*K.b+s^2*(K.y-K.a)
def U' (s : ℝ) := K.m-K.w₃-2*s*(K.b-K.m)+s^2*(K.y-K.a-K.b)
def delta (s : ℝ) := 2*s*(K.b-K.c)+s^2*(K.r*K.x-K.b-K.y+K.a)
def bill (v g s : ℝ) :=
  (v-3+3*g)*K.U s-2*(v-3/2)*K.U' s-2*(1/2-g)*K.delta s

theorem bill_eq (v g s : ℝ) :
    K.bill v g s = K.gap (fun i j=>
      price v g (K.d i) (K.d j) (K.p i j)*(K.p i j-s*K.d i)^2) := by
  unfold bill U U' delta
  rw [←K.gap_u,←K.gap_v,←K.gap_delta,←K.gap_mul,←K.gap_mul,←K.gap_mul,←K.gap_sub,←K.gap_sub]
  unfold gap
  apply K.eq_pair
  intro i j
  dsimp only [price]
  ring

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.gap_u
#print axioms L128.Paths.Kernel.gap_v
#print axioms L128.Paths.Kernel.gap_delta
#print axioms L128.Paths.Kernel.bill_eq
