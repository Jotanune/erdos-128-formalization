import Cubic.Scalar
import Bound23.TwoSlots

/- Symmetrisation is on ordered iid samples. In particular these are six
   orders including repetitions, even on diagonals of the distribution. -/
namespace L128.Bound23.Cubic
open Erdos128 Host Flags
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {w : V → ℝ}

def M2 (w : V → ℝ) (f : V → V → ℝ) := lawMean w fun i => lawMean w (f i)
def M3 (w : V → ℝ) (f : V → V → V → ℝ) := lawMean w fun i => M2 w (f i)

def push1 (w : V → ℝ) (f : V → Vector) : Vector :=
  fun i => lawMean w (fun x => f x i)
def push2 (w : V → ℝ) (f : V → V → Vector) : Vector :=
  fun i => M2 w (fun x y => f x y i)

theorem product_law (w : V → ℝ) (f : V × V → ℝ) :
    lawMean (Flags.productLaw w w) f = M2 w (fun x y => f (x,y)) := by
  simp only [lawMean,Fintype.sum_prod_type,Flags.productLaw,M2,Finset.mul_sum,mul_assoc]

theorem commute (w : V → ℝ) (f : V → V → ℝ) :
    M2 w (fun x y => f y x) = M2 w f := by
  simp only [lawMean,M2,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem swap12 (w : V → ℝ) (f : V → V → V → ℝ) :
    M3 w (fun x y z => f y x z) = M3 w f :=
  commute w (fun i j => lawMean w (f i j))
theorem swap23 (w : V → ℝ) (f : V → V → V → ℝ) :
    M3 w (fun x y z => f x z y) = M3 w f := by
  unfold M3
  apply congrArg (lawMean w)
  exact funext fun i => commute w (f i)

def sy (f : V → V → V → ℝ) (i j k : V) :=
  f i j k + f i k j + f j i k + f j k i + f k i j + f k j i

theorem m3_add (w : V → ℝ) (f g : V → V → V → ℝ) :
    M3 w (fun i j k => f i j k + g i j k) = M3 w f + M3 w g := by
  simp only [M3,M2,lawMean_add]
theorem m3_sub (w : V → ℝ) (f g : V → V → V → ℝ) :
    M3 w (fun i j k => f i j k - g i j k) = M3 w f - M3 w g := by
  simp only [M3,M2,lawMean_sub]
theorem symm_mean (w : V → ℝ) (f : V → V → V → ℝ) : M3 w (sy f) = 6*M3 w f := by
  have h₁ := swap12 w f
  have h₂ := swap23 w f
  have h₃ : M3 w (fun i j k => f j k i) = M3 w f :=
    (swap12 w (fun i j k => f i k j)).trans h₂
  have h₄ : M3 w (fun i j k => f k i j) = M3 w f :=
    (swap23 w (fun i j k => f j i k)).trans h₁
  have h₅ : M3 w (fun i j k => f k j i) = M3 w f :=
    (swap12 w (fun i j k => f k i j)).trans h₄
  unfold sy
  rw [m3_add,m3_add,m3_add,m3_add,m3_add,h₁,h₂,h₃,h₄,h₅];ring

theorem mean_le (hw : Normalized w) {f g : V → ℝ} (h : ∀ i, f i ≤ g i) :
    lawMean w f ≤ lawMean w g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i))

theorem mean_abs (hw : Normalized w) {f g : V → ℝ} (h : ∀ i, |f i| ≤ g i) :
    |lawMean w f| ≤ lawMean w g := by
  unfold lawMean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hw.1 _)]
  exact mul_le_mul_of_nonneg_left (h i) (hw.1 i)

theorem residual_sum (hw : Normalized w) {f g : V → V → V → ℝ}
    (h : ∀ i j k, |sy f i j k| ≤ 6*g i j k) : |M3 w f| ≤ M3 w g := by
  have hh : |M3 w (sy f)| ≤ M3 w (fun i j k => 6*g i j k) :=
    mean_abs hw (fun i => mean_abs hw (fun j => mean_abs hw (h i j)))
  rw [symm_mean,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)] at hh
  have hv : M3 w (fun i j k => 6*g i j k) = 6*M3 w g := by simp only [M3,M2,lawMean_smul]
  linarith only [hh,hv]

theorem dot_comm (n : ℕ) (u v : Vector) : dot n u v = dot n v u := by
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem dot_mean (w : V → ℝ) (f : V → Vector) (n : ℕ) (u : Vector) :
    lawMean w (fun i => dot n (f i) u) = dot n (push1 w f) u := by
  simp only [lawMean,dot,push1,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem mean_dot (w : V → ℝ) (f : V → Vector) (n : ℕ) (u : Vector) :
    lawMean w (fun i => dot n u (f i)) = dot n u (push1 w f) := by
  simp only [dot_comm n u,dot_mean]

theorem triple_dot (w : V → ℝ) (n : ℕ) (N : V → Vector) (U : V → V → Vector) :
    M3 w (fun i j k => dot n (N i) (U j k)) = dot n (push1 w N) (push2 w U) := by
  simp only [M3,M2,mean_dot,dot_mean]
  rfl

theorem move (hw : Normalized w) (u v : V → V → Vector) (a : V → Vector) {n : ℕ}
    (h : ∀ x y, ∀ i < n, 2*(v x y i-u x y i) = a x i+a y i) :
    ∀ i < n, push2 w v i - push2 w u i = push1 w a i := by
  intro i hi
  have he (x y : V) := h x y i hi
  have hh := congrArg (fun F => M2 w F) (show (fun x y : V => 2*(v x y i-u x y i)) =
    fun x y => a x i+a y i from funext fun x => funext (he x))
  simp only [M2,lawMean_smul,lawMean_sub,lawMean_add,lawMean_const hw] at hh
  unfold push2 M2 push1
  linarith only [hh]

end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.residual_sum
#print axioms L128.Bound23.Cubic.move
