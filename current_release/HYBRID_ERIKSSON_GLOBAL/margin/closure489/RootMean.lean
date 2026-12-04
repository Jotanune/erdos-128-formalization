import TwoRootCut
import Main_ForestPureMoment
open Finset R3Spectral
namespace CheapCutTwoRoots
variable {I J : Type} [Fintype I] [Fintype J]

structure Law (I : Type) [Fintype I] where
  w : I→ℝ
  nn : ∀ i,0≤w i
  mass : ∑ i,w i=1

namespace Law
def E (p : Law I) (f : I→ℝ) := avg p.w f

theorem cong (p : Law I) {f g : I→ℝ} (h : ∀ i,f i=g i) : p.E f = p.E g := congrArg p.E (funext h)

theorem mono (p : Law I) {f g : I→ℝ} (h : ∀ i,f i≤g i) : p.E f ≤ p.E g :=
  sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (p.nn i))

@[simp] theorem const (p : Law I) (a:ℝ) : p.E (fun _=>a)=a := by
  simp [E,avg,←sum_mul,p.mass]

theorem nonneg (p : Law I) {f : I→ℝ} (h : ∀ i,0≤f i) : 0≤p.E f :=
  (p.const 0) ▸ (p.mono h)

@[simp] theorem add (p : Law I) (f g : I→ℝ) : p.E (fun i=>f i+g i)=p.E f+p.E g := by
  simp [E,avg,mul_add,sum_add_distrib]

@[simp] theorem sub (p : Law I) (f g : I→ℝ) : p.E (fun i=>f i-g i)=p.E f-p.E g := by
  simp [E,avg,mul_sub,sum_sub_distrib]

@[simp] theorem neg (p : Law I) (f : I→ℝ) : p.E (fun i=> -f i)= -p.E f := by simp [E,avg]

theorem scale (p : Law I) (a:ℝ) (f : I→ℝ) : p.E (fun i=>a*f i)=a*p.E f := by
  unfold E avg;rw [mul_sum];apply sum_congr rfl;intro i _;ring

theorem scaleR (p : Law I) (a:ℝ) (f : I→ℝ) : p.E (fun i=>f i*a)=p.E f*a := by
  simpa only [mul_comm a] using p.scale a f

theorem swapE (p:Law I) (q:Law J) (f:I→J→ℝ) :
    p.E (fun i=>q.E (f i))=q.E (fun j=>p.E (fun i=>f i j)) :=
  swap p.w q.w f

theorem abs_le (p : Law I) (f : I→ℝ) : |p.E f| ≤ p.E (fun i=>|f i|) := by
  apply _root_.abs_le.mpr
  refine ⟨?_,p.mono fun i=>le_abs_self _⟩
  have bil:=p.mono (f:=fun i=> -f i) (g:=fun i=>|f i|) (fun i=>neg_le_abs _)
  rw [p.neg] at bil
  linarith

theorem sq_mean (p:Law I) (f:I→ℝ) : (p.E f)^2 ≤ p.E (fun i=>f i^2) := by
  have non:=p.nonneg (f:=fun i=>(f i-p.E f)^2) (fun i=>sq_nonneg _)
  have ex (i:I) : (f i-p.E f)^2 = f i^2-(2*p.E f)*f i+(p.E f)^2 := by ring
  simp only [ex,add,sub,scale,const] at non
  nlinarith only [non]

theorem double_swap (p:Law I) (f:I→I→ℝ) : p.E (fun i=>p.E (f i))=p.E (fun j=>p.E (fun i=>f i j)) := p.swapE p f
theorem prod_bound_one (p:Law I) {f:I→ℝ} (f0 : ∀ i,0≤f i) (f1 : ∀ i,f i≤1) : 0≤p.E f ∧ p.E f≤1 :=
  ⟨p.nonneg f0, (p.mono f1).trans_eq (p.const 1)⟩

end Law
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.Law.sq_mean


