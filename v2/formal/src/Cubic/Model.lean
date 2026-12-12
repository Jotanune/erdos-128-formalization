import Cubic.Means
import Operator.PairMean

namespace L128.Bound23.Cubic
open Erdos128 Host Flags
noncomputable section
set_option maxHeartbeats 1500000

structure Data (I : Type*) where
  n : ℕ
  marked : Bool
  c : ℝ
  h : ℝ
  x : I → ℝ
  p : I → ℝ
  q : I → ℝ
  v : I → ℝ
  m : I → ℝ
  tax : I → ℝ
  N : I → Vector
  D : I → Vector

structure Side (I : Type*) where
  s : ℝ
  U : I → I → Vector
  B : I → I → I → ℝ

variable {V I : Type*}

def Data.pull (a : Data I) (f : V → I) : Data V :=
  ⟨a.n,a.marked,a.c,a.h,a.x ∘ f,a.p ∘ f,a.q ∘ f,a.v ∘ f,a.m ∘ f,a.tax ∘ f,a.N ∘ f,a.D ∘ f⟩
def Side.pull (z : Side I) (f : V → I) : Side V :=
  ⟨z.s,fun i j => z.U (f i) (f j),fun i j k => z.B (f i) (f j) (f k)⟩

def tangent (mark : Bool) (h d q v m : ℝ) :=
  if mark then 2*b*(2*q*v-m*v^2) else (4*b+h*d)*q^2

def Data.light (a : Data I) (s : ℝ) (i j k : I) := (s-4*b+a.c*a.x i)*(a.q j*a.q k)
def Data.heavy (a : Data I) (i j k : I) :=
  if a.marked then 2*b*(2*(a.q j*a.v k)-a.m i*(a.v j*a.v k))
  else (4*b+a.h*a.x i)*(a.q j*a.q k)
def Data.residual (a : Data I) (z : Side I) (i j k : I) :=
  a.light z.s i j k - a.heavy i j k - dot a.n (a.N i) (z.U j k)

def Data.value (a : Data I) (z : Side I) (i j k l : I) (edge correction : ℝ) :=
  (edge-2*b)*(a.q k*a.q l)
   - a.x i*(a.light z.s j k l + a.heavy j k l)/2
   + (a.x i*a.x j*dot a.n (a.N k) (a.N l) + dot a.n (z.U i j) (z.U k l))/4
   + a.tax i*z.B j k l/2
   + correction*dot a.n (a.D k) (a.D l)/4

variable [Fintype V] {w : V → ℝ} (a : Data V) (z : Side V)

def Data.T (a : Data V) (w : V → ℝ) :=
  tangent a.marked a.h (lawMean w a.x) (lawMean w a.q) (lawMean w a.v) (lawMean w a.m)

theorem product_mean (w f g : V → ℝ) :
    M2 w (fun x y => f x * g y) = lawMean w f * lawMean w g := by
  simp only [M2,lawMean_smul,mean_right]

theorem mean_light (hw : Normalized w) (s : ℝ) :
    M3 w (a.light s) = Y s a.c (lawMean w a.x) (lawMean w a.q) := by
  unfold Data.light
  simp only [M3,M2,Data.light,lawMean_smul,mean_right,lawMean_add,lawMean_const hw,Y,pow_two]

theorem mean_heavy (hw : Normalized w) :
    M3 w a.heavy = a.T w := by
  unfold Data.heavy
  cases h : a.marked <;>
    simp only [M3,M2,Data.heavy,h,Bool.false_eq_true,if_false,if_true,lawMean_smul,
     mean_right,lawMean_add,lawMean_sub,lawMean_const hw,Data.T,tangent,pow_two] <;> ring

theorem estimate (hw : Normalized w)
    (he : ∀ i j k, |sy (a.residual z) i j k| ≤ 6*z.B i j k) :
    |Y z.s a.c (lawMean w a.x) (lawMean w a.q) - a.T w -
        dot a.n (push1 w a.N) (push2 w z.U)| ≤ M3 w z.B := by
  have H := residual_sum hw he
  unfold Data.residual at H
  rw [m3_sub,m3_sub,mean_light a hw,mean_heavy a hw,triple_dot] at H
  exact H

theorem pair_dot (w : V → ℝ) (n : ℕ) (u : V → Vector) :
    M2 w (fun x y => dot n (u x) (u y)) = norm n (push1 w u) := by
  simp only [M2,mean_dot,dot_mean,norm]

theorem second_dot (w : V → ℝ) (n : ℕ) (u : V → V → Vector) :
    M2 w (fun i j => M2 w (fun k l => dot n (u i j) (u k l))) = norm n (push2 w u) := by
  simp only [M2,mean_dot,dot_mean]
  rfl

def M4 (w : V → ℝ) (f : V → V → V → V → ℝ) :=
  M2 w (fun i j => M2 w (f i j))
theorem m4_add (w : V → ℝ) (f g : V → V → V → V → ℝ) :
    M4 w (fun i j k l => f i j k l + g i j k l) = M4 w f + M4 w g := by
  simp only [M4,M2,lawMean_add]
theorem m4_sub (w : V → ℝ) (f g : V → V → V → V → ℝ) :
    M4 w (fun i j k l => f i j k l - g i j k l) = M4 w f - M4 w g := by
  simp only [M4,M2,lawMean_sub]
theorem m4_div (w : V → ℝ) (f : V → V → V → V → ℝ) (s : ℝ) :
    M4 w (fun i j k l => f i j k l/s) = M4 w f /s := by
  simp only [M4,M2,mean_div]

theorem m4_split (w : V → ℝ) (f g : V → V → ℝ) :
    M4 w (fun i j k l => f i j * g k l) = M2 w f * M2 w g := by
  simp only [M4,M2,lawMean_smul,mean_right]

theorem m4_start (w : V → ℝ) (f : V → ℝ) (g : V → V → V → ℝ) :
    M4 w (fun i j k l => f i * g j k l) = lawMean w f * M3 w g := by
  simp only [M4,M2,M3,lawMean_smul,mean_right]

def amount (a : Data V) (z : Side V) (G : SimpleGraph V) (w : V → ℝ) :=
  full a.n (2*energy G (purchased w a.p)) (lawMean w a.x) (lawMean w a.q)
    (a.T w) a.c z.s (lawMean w a.tax) (M3 w z.B) (push1 w a.N) (push2 w z.U)

theorem expansion (hw : Normalized w) (G : SimpleGraph V) (C : V × V → ℝ) :
    M4 w (fun i j k l => a.value z i j k l (edgeMoment G a.p (i,j)) (C (i,j))) =
      amount a z G w + lawMean (Flags.productLaw w w) C * norm a.n (push1 w a.D)/4 := by
  have he : M2 w (fun i j => edgeMoment G a.p (i,j) - 2*b) =
      2*energy G (purchased w a.p) - 2*b := by
    rw [← product_law w (fun y => edgeMoment G a.p y - 2*b)]
    rw [lawMean_sub,edge_average,lawMean_const (product_normalized hw hw)]
  unfold Data.value
  rw [m4_add,m4_add,m4_add,m4_sub,m4_div,m4_div,m4_div,m4_div,m4_add]
  rw [m4_split w (fun i j => edgeMoment G a.p (i,j)-2*b) (fun k l => a.q k*a.q l)]
  rw [m4_start w a.x (fun j k l => a.light z.s j k l+a.heavy j k l)]
  rw [m4_split w (fun i j => a.x i*a.x j) (fun k l => dot a.n (a.N k) (a.N l))]
  rw [m4_start w a.tax z.B,m4_split w (fun i j => C (i,j)) (fun k l => dot a.n (a.D k) (a.D l))]
  rw [m3_add,mean_light a hw,mean_heavy a hw,he,product_mean,product_mean,pair_dot,pair_dot,
    ← product_law w C]
  rw [show M4 w (fun i j k l => dot a.n (z.U i j) (z.U k l)) = norm a.n (push2 w z.U)
      from second_dot w _ _]
  unfold amount full
  ring

end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.estimate
#print axioms L128.Bound23.Cubic.expansion
