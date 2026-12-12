import Paths.Finite

/- Finite probability spaces. Edge intensities may be fractional. -/
namespace L128.Paths
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1300000

structure Kernel (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  W : ι → ι → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i,w i = 1
  bounds : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1
  sym : ∀ i j, W i j = W j i
  tf : ∀ i j k, W i j * (W i k * W j k) = 0

namespace Kernel
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

def av (f : ι → ℝ) := ∑ i,K.w i * f i
def pair (f : ι → ι → ℝ) := K.av fun i=>K.av fun j=>f i j
def tr (f : ι → ι → ι → ℝ) := K.av fun i=>K.av fun j=>K.av fun k=>f i j k

theorem eq_av {f g : ι → ℝ} (h : ∀ i,f i=g i) : K.av f = K.av g := congrArg K.av (funext h)

theorem eq_pair {f g : ι → ι → ℝ} (h : ∀ i j,f i j=g i j) :
    K.pair f = K.pair g := congrArg K.pair (funext fun i=>funext (h i))

theorem eq_tr {f g : ι → ι → ι → ℝ} (h : ∀ i j k,f i j k=g i j k) :
    K.tr f = K.tr g := congrArg K.tr (funext fun i=>funext fun j=>funext (h i j))

theorem av_const (c : ℝ) : K.av (fun _=>c) = c := by
  simp only [av,← sum_mul,K.mass,one_mul]

theorem av_add (f g : ι → ℝ) : K.av (fun i=>f i+g i)=K.av f+K.av g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_sub (f g : ι → ℝ) : K.av (fun i=>f i-g i)=K.av f-K.av g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem av_mul (a : ℝ) (f : ι → ℝ) : K.av (fun i=>a*f i)=a*K.av f := by
  simp only [av,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

theorem av_mul' (f : ι → ℝ) (a : ℝ) : K.av (fun i=>f i*a)=K.av f*a := by
  simp only [av,sum_mul,mul_assoc]

theorem av_div (f : ι → ℝ) (a : ℝ) : K.av (fun i=>f i/a)=K.av f/a := by
  simp only [div_eq_mul_inv,K.av_mul']

theorem av_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ K.av f :=
  sum_nonneg fun i _=>mul_nonneg (K.nn i) (h i)

theorem av_mono {f g : ι → ℝ} (h : ∀ i,f i ≤ g i) : K.av f ≤ K.av g :=
  sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (h i) (K.nn i)

theorem swap (f : ι → ι → ℝ) :
    K.av (fun i=>K.av (fun j=>f i j))=K.av (fun j=>K.av (fun i=>f i j)) := by
  simp only [av,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

theorem swap_pair (f : ι → ι → ℝ) : K.pair f = K.pair (fun j i=>f i j) := K.swap f
theorem swap_left (f : ι → ι → ι → ℝ) : K.tr f = K.tr (fun j i k=>f i j k) :=
  K.swap (fun i j=>K.av (f i j))
theorem swap_right (f : ι → ι → ι → ℝ) : K.tr f = K.tr (fun i k j=>f i j k) :=
  K.eq_av fun i=>K.swap (f i)
theorem cycle (f : ι → ι → ι → ℝ) : K.tr f = K.tr (fun j k i=>f i j k) :=
  (K.swap_left f).trans (K.swap_right (fun j i k=>f i j k))

def d (i : ι) := K.av (K.W i)
def p (i j : ι) := K.av fun a=>K.W i a*K.W j a
def T (i j k : ι) := K.av fun a=>K.W i a*K.W j a*K.W k a
def e (i : ι) := K.av fun j=>K.W i j*K.d j

theorem d_eq : K.d=Paths.d K.w K.W := rfl
theorem p_eq : K.p=Paths.p K.w K.W := by
  funext i j
  simp only [p,Paths.p,av,mul_assoc]
theorem T_eq : K.T=Paths.T K.w K.W := by
  funext i j k
  simp only [T,Paths.T,av,mul_assoc]

theorem degree (i : ι) : 0≤K.d i ∧ K.d i≤1 := by
  refine ⟨K.av_nonneg (fun j=>(K.bounds i j).1),?_⟩
  exact (K.av_mono (f:=K.W i) (g:=fun _=>1) (fun j=>(K.bounds i j).2)).trans_eq (K.av_const 1)

theorem p_sym (i j : ι) : K.p i j=K.p j i := K.eq_av fun _=>mul_comm _ _
theorem T_sym (i j k : ι) : K.T i j k=K.T j i k := K.eq_av fun _=>by ring
theorem T_right (i j k : ι) : K.T i j k=K.T i k j := K.eq_av fun _=>by ring

theorem p_edge (i j : ι) : K.W i j*K.p i j=0 := by
  rw [p,← K.av_mul]
  simp only [K.tf,K.av_const]

theorem T_edge (i j k : ι) : K.W i j*K.T i j k=0 := by
  rw [T,← K.av_mul]
  exact Eq.trans (K.eq_av (g:=fun _=>0) (fun t=>by rw [←mul_assoc,K.tf,zero_mul])) (K.av_const 0)

def r := K.av K.d
def x := K.av fun i=>K.d i^2
def y := K.av fun i=>K.d i^3
def z := K.av fun i=>K.d i*K.e i
def u := K.pair fun i j=>K.p i j^2
def a := K.av fun i=>K.d i^4
def b := K.av fun i=>K.d i^2*K.e i
def c := K.av fun i=>K.e i^2
def m := K.pair fun i j=>K.d i*K.p i j^2
def w₃ := K.pair fun i j=>K.p i j^3
def pent := K.tr fun i j k=>K.W j k*K.p i j*K.p i k
def V := K.x-K.r^2
def J := K.y-K.z

theorem average_col (j : ι) : K.av (fun i=>K.W i j)=K.d j := K.eq_av fun i=>K.sym i j
theorem avg_e : K.av K.e=K.x := by
  unfold e
  rw [K.swap]
  simp only [K.av_mul',K.average_col,pow_two,x]
theorem avg_p (i : ι) : K.av (K.p i)=K.e i := by
  unfold p
  rw [K.swap]
  simp only [K.av_mul,K.average_col,e]

end Kernel
end
end L128.Paths
#print axioms L128.Paths.Kernel.avg_e
#print axioms L128.Paths.Kernel.avg_p
