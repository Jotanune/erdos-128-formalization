import Paths.Bernstein

namespace L128.Paths.Plan
open Digits Digits.Expr
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
@[simp] theorem num0 (x : ℝ) : val x 0 = 0 := by rw [eval_nat]; norm_num
@[simp] theorem num1 (x : ℝ) : val x 1 = 1 := by rw [eval_nat]; norm_num
@[simp] theorem num2 (x : ℝ) : val x 2 = 2 := by rw [eval_nat]; norm_num
@[simp] theorem num3 (x : ℝ) : val x 3 = 3 := by rw [eval_nat]; norm_num
@[simp] theorem num4 (x : ℝ) : val x 4 = 4 := by rw [eval_nat]; norm_num
@[simp] theorem num5 (x : ℝ) : val x 5 = 5 := by rw [eval_nat]; norm_num
@[simp] theorem num6 (x : ℝ) : val x 6 = 6 := by rw [eval_nat]; norm_num
@[simp] theorem num8 (x : ℝ) : val x 8 = 8 := by rw [eval_nat]; norm_num
@[simp] theorem num9 (x : ℝ) : val x 9 = 9 := by rw [eval_nat]; norm_num
@[simp] theorem num10 (x : ℝ) : val x 10 = 10 := by rw [eval_nat]; norm_num
@[simp] theorem num12 (x : ℝ) : val x 12 = 12 := by rw [eval_nat]; norm_num
@[simp] theorem num15 (x : ℝ) : val x 15 = 15 := by rw [eval_nat]; norm_num
@[simp] theorem num18 (x : ℝ) : val x 18 = 18 := by rw [eval_nat]; norm_num
@[simp] theorem num19 (x : ℝ) : val x 19 = 19 := by rw [eval_nat]; norm_num
@[simp] theorem num21 (x : ℝ) : val x 21 = 21 := by rw [eval_nat]; norm_num
@[simp] theorem num25 (x : ℝ) : val x 25 = 25 := by rw [eval_nat]; norm_num
@[simp] theorem num27 (x : ℝ) : val x 27 = 27 := by rw [eval_nat]; norm_num
@[simp] theorem num36 (x : ℝ) : val x 36 = 36 := by rw [eval_nat]; norm_num
@[simp] theorem num99 (x : ℝ) : val x 99 = 99 := by rw [eval_nat]; norm_num
@[simp] theorem num100 (x : ℝ) : val x 100 = 100 := by rw [eval_nat]; norm_num

def α : Expr := X^2+3*X+1
def β : Expr := X*(X+3)^2
def π : Expr := X*(X+2)
def σ : Expr := X+1
def v : Expr := X+2
def N : Expr := X+(1:Expr)/2
def g : Expr := (2*X+1)/3
def C : Expr := X*π
def H : Expr := α/2-g
def q : Expr := (v^2+9)*π-4*N
def f : Expr := ((3+6*v-v^2)*π*α+18*g*π+2*C-8*N*σ)/2
def scale : Expr := 3*π*β+2*(σ*q-f)

def i : Bool → Expr
 | false => (4-X)/6
 | true => (3-X)/5
def j : Bool → Expr
 | false => (9-6*X)/10
 | true => (19-12*X)/20
def kb : Bool → Expr
 | false => 3*(α-(21*β)/100)/2
 | true => 2*β/25

/- Slots for the uncentered linear functional. Keeping these as
parameters makes the check independent of the two polynomial choices. -/
structure Coefs where
  lx : Expr
  ly : Expr
  lz : Expr
  lu : Expr
  lrr : Expr
  t1 : Expr
  t2 : Expr
  t3 : Expr
  t4 : Expr
  t5 : Expr
  V : Expr
  A : Expr
  G : Expr
  S : Expr
  U1 : Expr
  U2 : Expr
  U3 : Expr
  p0 : Expr
  p1 : Expr
  p2 : Expr
  p3 : Expr
  alt : Expr

def setup (b : Bool) : Coefs where
  lx := α^3*q*scale*((β-2*α)*σ-α*kb b)
  ly := -(α^3*q*scale*α*β)/100
  lz := -(99*α^3*q*scale*α*β)/100
  lu := α^3*q*scale*α*β
  lrr := α^3*q*scale*α*kb b
  t1 := π*α^2*q*β^2
  t2 := 2*α*q*β^2
  t3 := π^3*q*β^2
  t4 := α^2
  t5 := (q-12*π)*α^4*q*β^2/4
  V := v*α
  A := α
  G := g
  S := σ
  U1 := C
  U2 := 2*N*α
  U3 := 2*H
  p0 := α*(f-σ*q)
  p1 := -(i b*q*α*β)
  p2 := (i b*q*α-f)*β
  p3 := q*α*β
  alt := j b

theorem alpha_val (t : ℝ) : val t α=Paths.A t := by simp [α,Paths.A]
theorem beta_val (t : ℝ) : val t β=Paths.Bden t := by simp [β,Paths.Bden]
theorem pi_val (t : ℝ) : val t π=Paths.A t-(t+1) := by
  simp [π,Paths.A]
  ring
theorem spec_h (t : ℝ) : val t H = Paths.A t/2 - val t g := by
  norm_num [H,alpha_val]

end L128.Paths.Plan
#print axioms L128.Paths.Plan.alpha_val
#print axioms L128.Paths.Plan.beta_val
#print axioms L128.Paths.Plan.pi_val
