import Cayley_OctagonModes
open Finset
namespace SparseHalfSuite.QuadraticField
noncomputable section

theorem square_descent (n m : ℕ) (eq : m*m=2*(n*n)) : n=0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_contra nz
    have parity (p q : ℕ) (e : p*p=2*q) : p%2=0 := by
      have z := congrArg (fun t : ℕ=>t%2) e
      change p*p%2=2*q%2 at z
      rw [Nat.mul_mod p p 2] at z
      by_contra no
      have one : p%2=1 := by omega
      simp [one] at z
    have me := parity m _ eq
    have m2 : m=2*(m/2) := by omega
    let r := m/2
    have n_eq : n*n=2*(r*r) := by
      have e : (2*r)*(2*r)=2*(n*n) := by simpa only [show 2*r=m by omega] using eq
      nlinarith
    have ne := parity n _ n_eq
    let s := n/2
    have se : 2*s=n := by dsimp [s];omega
    have rm : r*r=2*(s*s) := by
      have e : (2*s)*(2*s)=2*(r*r) := by rw [se,n_eq]
      nlinarith
    have zero := ih s (by dsimp [s];omega) r rm
    omega

theorem independent (a b : ℤ) (vanish : (a:ℝ)+(b:ℝ)*Real.sqrt 2=0) : a=0 ∧ b=0 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have e : (a:ℝ)*(a:ℝ)=2*((b:ℝ)*(b:ℝ)) := by
    have v : (a:ℝ)= -(b:ℝ)*Real.sqrt 2 := by linarith
    rw [v];nlinarith only [congrArg (fun t : ℝ=>((b:ℝ)^2)*t) sq]
  have z : a*a=2*(b*b) := by exact_mod_cast e
  have ab := congrArg Int.natAbs z
  simp only [Int.natAbs_mul] at ab
  have bz := square_descent b.natAbs a.natAbs ab
  have b0 : b=0 := Int.natAbs_eq_zero.mp bz
  subst b;simp at vanish;exact ⟨by exact_mod_cast vanish,rfl⟩

/-- Two real coordinates from the same rational quadratic number under the
two real embeddings. Denominators are represented by positive naturals. -/
def Related (x y : ℝ) : Prop := ∃ d : ℕ,0<d ∧ ∃ a b : ℤ,
  d*x=a+b*Real.sqrt 2 ∧ d*y=a-b*Real.sqrt 2

theorem unique {x y z : ℝ} (l : Related x y) (r : Related x z) : y=z := by
  obtain ⟨d,hd,a,b,dx,dy⟩ := l
  obtain ⟨e,he,c,f,ex,ez⟩ := r
  have eq : (((e:ℤ)*a-(d:ℤ)*c:ℤ):ℝ)+(((e:ℤ)*b-(d:ℤ)*f:ℤ):ℝ)*Real.sqrt 2=0 := by
    push_cast;linear_combination (d:ℝ)*ex-(e:ℝ)*dx
  obtain ⟨A,B⟩ := independent _ _ eq
  have aa : (e:ℝ)*a-d*c=0 := by exact_mod_cast A
  have bb : (e:ℝ)*b-d*f=0 := by exact_mod_cast B
  have paid : (d:ℝ)*e*(y-z)=0 := by linear_combination (e:ℝ)*dy-(d:ℝ)*ez+aa-Real.sqrt 2*bb
  have pos : 0<(d:ℝ)*e := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp paid).resolve_left pos.ne')

theorem zero : Related 0 0 := ⟨1,by decide,0,0,by norm_num,by norm_num⟩

theorem plus {x y z t : ℝ} (left : Related x y) (right : Related z t) : Related (x+z) (y+t) := by
  obtain ⟨d,hd,a,b,dx,dy⟩ := left
  obtain ⟨e,he,c,f,ex,ez⟩ := right
  refine ⟨d*e,Nat.mul_pos hd he,(e:ℤ)*a+d*c,(e:ℤ)*b+d*f,?_,?_⟩
  · push_cast;linear_combination (e:ℝ)*dx+(d:ℝ)*ex
  · push_cast;linear_combination (e:ℝ)*dy+(d:ℝ)*ez

theorem times {x y z t : ℝ} (left : Related x y) (right : Related z t) : Related (x*z) (y*t) := by
  obtain ⟨d,hd,a,b,dx,dy⟩ := left
  obtain ⟨e,he,c,f,ex,ez⟩ := right
  refine ⟨d*e,Nat.mul_pos hd he,a*c+2*b*f,a*f+b*c,?_,?_⟩
  all_goals push_cast
  · rw [show (d:ℝ)*e*(x*z)=(d*x)*(e*z) by ring,dx,ex]
    linear_combination (b:ℝ)*f*(Real.sq_sqrt (by norm_num : (0:ℝ)≤2))
  · rw [show (d:ℝ)*e*(y*t)=(d*y)*(e*t) by ring,dy,ez]
    linear_combination (b:ℝ)*f*(Real.sq_sqrt (by norm_num : (0:ℝ)≤2))

theorem summed {I : Type} (s : Finset I) (x y : I→ℝ) (h : ∀ i∈s,Related (x i) (y i)) :
    Related (∑ i∈s,x i) (∑ i∈s,y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact plus (h i (mem_insert_self _ _)) (ih (fun j hj=>h j (mem_insert_of_mem hj)))

end
end SparseHalfSuite.QuadraticField
#print axioms SparseHalfSuite.QuadraticField.square_descent
#print axioms SparseHalfSuite.QuadraticField.independent
#print axioms SparseHalfSuite.QuadraticField.unique
#print axioms SparseHalfSuite.QuadraticField.zero
#print axioms SparseHalfSuite.QuadraticField.plus
#print axioms SparseHalfSuite.QuadraticField.times
#print axioms SparseHalfSuite.QuadraticField.summed
