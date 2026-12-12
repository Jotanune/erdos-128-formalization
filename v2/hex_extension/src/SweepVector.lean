import ThirdBlocks
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

def amount (A : R→ℝ) : ℝ:=∑ i,A i
def head (A u : R→ℝ) : R→ℝ:=fun i=>A i*u i
def tail (A u : R→ℝ) : R→ℝ:=fun i=>A i*(1-u i)
def lead (i j : R) : ℝ:=if i<j then 1 else if i=j then 1/2 else 0
def tri (A B : R→ℝ) : ℝ:=∑ i,∑ j,A i*B j*lead i j
def front (A B u : R→ℝ) : ℝ:=
  amount A*amount (head A u)-amount (head A u)^2/2+tri (head B u) (head A u)
def loss (A B u : R→ℝ) : ℝ:=tri (tail B u) (head A u)
def fee (A B u : R→ℝ) : ℝ:=∑ i,if 0<u i then A i*B i/4 else 0
def score (A B u : R→ℝ) : ℝ:=front A B u - (3/10)*amount (head A u)-fee A B u

variable (A B u : R→ℝ)
omit [Fintype R] [LinearOrder R] in
@[simp] theorem head_full : head A 1=A:=by funext i;simp [head]
omit [Fintype R] [LinearOrder R] in
@[simp] theorem tail_full : tail A 1=0:=by funext i;simp [tail]
omit [Fintype R] [LinearOrder R] in
@[simp] theorem head_empty : head A 0=0:=by funext i;simp [head]
omit [Fintype R] [LinearOrder R] in
@[simp] theorem tail_empty : tail A 0=A:=by funext i;simp [tail]
omit [Fintype R] [LinearOrder R] in
theorem head_tail : head A u + tail A u = A:=by funext i;simp [head,tail];ring

omit [Fintype R] in
theorem lead_skew (i j : R) : lead i j+lead j i=1:=by
  rcases lt_trichotomy i j with lo|eq|hi
  · simp [lead,lo,lo.not_ge,lo.ne,lo.ne',lo.not_gt]
  · subst j;norm_num [lead]
  · simp [lead,hi,hi.not_ge,hi.ne,hi.ne',hi.not_gt]

omit [Fintype R] in
theorem lead_bounds (i j : R) : 0≤lead i j ∧ lead i j≤1:=by
  unfold lead
  split_ifs <;> constructor <;> norm_num

omit [LinearOrder R] in
theorem mass_tail : amount (tail A u)=amount A-amount (head A u):=by
  simp only [amount,tail,head,mul_sub,mul_one,sum_sub_distrib]

theorem tri_skew : tri A B + tri B A=amount A*amount B:=by
  unfold tri amount
  conv_lhs=>rhs;rw [sum_comm]
  rw [←sum_add_distrib,sum_mul]
  refine sum_congr rfl fun i _=>?_
  rw [←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _=>?_
  rw [mul_comm (B j) (A i),←mul_add,lead_skew,mul_one]

theorem tri_tail : tri (tail A u) B=tri A B-tri (head A u) B:=by
  simp only [tri,tail,head,mul_sub,mul_one,sub_mul,sum_sub_distrib]

theorem tri_right : tri A (tail B u)=tri A B-tri A (head B u):=by
  simp only [tri,tail,head,mul_sub,mul_one,sub_mul,sum_sub_distrib]

@[simp] theorem tri_left_zero : tri (0:R→ℝ) A=0:=by simp [tri]
@[simp] theorem tri_right_zero : tri A (0:R→ℝ)=0:=by simp [tri]
omit [LinearOrder R] in
@[simp] theorem amount_zero : amount (0:R→ℝ)=0:=by simp [amount]

variable {A B}
theorem tri_nonneg (h : ∀ i,0≤A i) (g : ∀ i,0≤B i) : 0≤tri A B:=by
  exact sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (mul_nonneg (h i) (g j))
    (lead_bounds i j).1

theorem tri_upper (h : ∀ i,0≤A i) (g : ∀ i,0≤B i) : tri A B≤amount A*amount B:=by
  rw [←tri_skew]
  exact le_add_of_nonneg_right (tri_nonneg g h)

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.head_full
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tail_full
#print axioms SparseHalfSuite.Graphon.Third.Sweep.head_empty
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tail_empty
#print axioms SparseHalfSuite.Graphon.Third.Sweep.head_tail
#print axioms SparseHalfSuite.Graphon.Third.Sweep.lead_skew
#print axioms SparseHalfSuite.Graphon.Third.Sweep.lead_bounds
#print axioms SparseHalfSuite.Graphon.Third.Sweep.mass_tail
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tri_skew
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tri_tail
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tri_right
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tri_left_zero
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tri_right_zero
#print axioms SparseHalfSuite.Graphon.Third.Sweep.amount_zero
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tri_nonneg
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tri_upper
