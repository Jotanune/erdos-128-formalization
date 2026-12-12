import Erdos128.IndependentCompletion
import Verify.Split

/-! Fractional occupations and edge intensities. Every undirected edge contributes once. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

def mass (f : V → ℝ) : ℝ := ∑ x, f x
def D (A : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ := lawMean f (A x)
def J (A : V → V → ℝ) (f g : V → ℝ) : ℝ := lawMean f (D A g)
def E (A : V → V → ℝ) (f : V → ℝ) : ℝ := J A f f/2
def rho (A : V → V → ℝ) (f : V → ℝ) : ℝ := J A f f

def goal : ℝ := 4859/20000
def ceiling : ℝ := 2433/10000
def lower : ℝ := 32441/100000
def upper : ℝ := 8537/25000
def gamma : ℝ := 2321/5000
def cap : ℝ := 2/5

structure Scene (G : SimpleGraph V) (w : V → ℝ) (A : V → V → ℝ) : Prop where
  tf : TriangleFree G
  hw : Normalized w
  sym : ∀ i j, A i j=A j i
  lo : ∀ i j, 0 ≤ A i j
  hi : ∀ i j, A i j ≤ 1
  off : ∀ i j, ¬ G.Adj i j → A i j=0

def Proper (G : SimpleGraph V) (χ : V → Fin 3) : Prop :=
  ∀ i j, G.Adj i j → χ i ≠ χ j

def High (A : V → V → ℝ) (w : V → ℝ) (b : ℝ) : Prop :=
  ∀ f, PhysicalHalf w f → b ≤ E A f

structure Obstruction (G : SimpleGraph V) (w : V → ℝ) (A : V → V → ℝ) : Prop
    extends Scene G w A where
  half : High A w (1/50)
  low : rho A w ≤ ceiling

theorem mass_add (f g : V → ℝ) : mass (fun i=> f i+g i)=mass f+mass g := sum_add_distrib
theorem mass_sub (f g : V → ℝ) : mass (fun i=> f i-g i)=mass f-mass g := sum_sub_distrib
theorem mass_scale (f : V → ℝ) (c : ℝ) : mass (fun i=>c*f i)=c*mass f :=
  (mul_sum _ _ _).symm

theorem mean_add (f g k : V → ℝ) : lawMean (fun i=>f i+g i) k=lawMean f k+lawMean g k := by
  simp only [lawMean,add_mul,sum_add_distrib]
theorem mean_sub (f g k : V → ℝ) : lawMean (fun i=>f i-g i) k=lawMean f k-lawMean g k := by
  simp only [lawMean,sub_mul,sum_sub_distrib]
theorem mean_scale (f k : V → ℝ) (c : ℝ) : lawMean (fun i=>c*f i) k=c*lawMean f k := by
  simp only [lawMean,mul_assoc,←mul_sum]
theorem mean_const (f : V → ℝ) (c : ℝ) : lawMean f (fun _=>c)=mass f*c :=
  (sum_mul _ _ _).symm
theorem mean_right (f g : V → ℝ) (c : ℝ) : lawMean f (fun i=>g i*c)=lawMean f g*c := by
  simp only [lawMean,sum_mul,mul_assoc]

theorem J_add (A : V → V → ℝ) (f g k : V → ℝ) :
    J A (fun i=>f i+g i) k=J A f k+J A g k := mean_add _ _ _
theorem J_sub (A : V → V → ℝ) (f g k : V → ℝ) :
    J A (fun i=>f i-g i) k=J A f k-J A g k := mean_sub _ _ _
theorem J_scale (A : V → V → ℝ) (f g : V → ℝ) (c : ℝ) :
    J A (fun i=>c*f i) g=c*J A f g := mean_scale _ _ _
theorem J_sym (h : Scene G w A) (f g : V → ℝ) : J A f g = J A g f := by
  unfold J D lawMean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
  rw [h.sym]
  ring

theorem E_add (h : Scene G w A) (f g : V → ℝ) :
    E A (fun i=>f i+g i)=E A f+J A f g+E A g := by
  unfold E
  rw [J_add,J_sym h f,J_sym h g,J_add,J_add,J_sym h g f]
  ring

theorem E_sub (h : Scene G w A) (f g : V → ℝ) :
    E A (fun i=>f i-g i)=E A f-J A f g+E A g := by
  unfold E
  rw [J_sub,J_sym h f,J_sym h g,J_sub,J_sub,J_sym h g f]
  ring

theorem D_mono (h : Scene G w A) (hfg : ∀ i,f i≤g i) (x : V) : D A f x≤D A g x :=
  sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hfg i) (h.lo x i)

theorem D_nonneg (h : Scene G w A) (hf : ∀ i, 0≤f i) (x : V) : 0 ≤ D A f x :=
  sum_nonneg fun i _=>mul_nonneg (hf i) (h.lo x i)

theorem D_mass (h : Scene G w A) (hf : ∀ i, 0≤f i) (x : V) : D A f x ≤ mass f :=
  sum_le_sum fun i _=>mul_le_of_le_one_right (hf i) (h.hi x i)

theorem E_mono (h : Scene G w A) (hf : ∀ i,0 ≤ f i) (hfg : ∀ i,f i ≤ g i) :
    2*E A f ≤ J A f g := by
  rw [E,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (D_mono h hfg i) (hf i)

theorem E_support (h : Scene G w A) (hf : ∀ i,0 ≤ f i) : E A f ≤ energy G f := by
  unfold E J D lawMean energy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _=>?_
  rw [mul_sum]
  refine sum_le_sum fun j _=>?_
  by_cases e : G.Adj i j
  · rw [if_pos e,←mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (hf i) (hf j)) (h.hi i j)
  · simp [e,h.off i j e]

theorem E_zero (h : Scene G w A)
    (hi : ∀ x y, f x ≠ 0 → f y ≠ 0 → ¬G.Adj x y) : E A f=0 := by
  unfold E J D lawMean
  rw [show (∑ i,f i*(∑ j,f j*A i j))=0 from ?_,zero_div]
  refine sum_eq_zero fun i _=>?_
  by_cases hi' : f i=0
  · rw [hi',zero_mul]
  rw [show (∑ j,f j*A i j)=0 from ?_,mul_zero]
  refine sum_eq_zero fun j _=>?_
  by_cases hj : f j=0
  · rw [hj,zero_mul]
  rw [h.off i j (hi _ _ hi' hj),mul_zero]

end
end L128.Colours
#print axioms L128.Colours.J_sym
#print axioms L128.Colours.E_add
#print axioms L128.Colours.E_support
#print axioms L128.Colours.E_zero
