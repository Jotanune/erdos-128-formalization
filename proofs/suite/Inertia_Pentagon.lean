import R3_Extremum
namespace SparseHalfSuite.PentagonGluing
noncomputable section
def mass (x : Fin 5 → ℝ) := x 0 + x 1 + x 2 + x 3 + x 4
def squares (x : Fin 5 → ℝ) := (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 + (x 4)^2
def edges (x : Fin 5 → ℝ) := x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0
def diagonals (x : Fin 5 → ℝ) := x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 0 + x 4 * x 1

/-- In cyclic order the first column is (7,11,1,1,11)/31. -/
def mix (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => (7*x 0 + 11*x 1 + 1*x 2 + 1*x 3 + 11*x 4)/31
  | 1 => (11*x 0 + 7*x 1 + 11*x 2 + 1*x 3 + 1*x 4)/31
  | 2 => (1*x 0 + 11*x 1 + 7*x 2 + 11*x 3 + 1*x 4)/31
  | 3 => (1*x 0 + 1*x 1 + 11*x 2 + 7*x 3 + 11*x 4)/31
  | _ => (11*x 0 + 1*x 1 + 1*x 2 + 11*x 3 + 7*x 4)/31
def coeff (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => (5*(x 4+x 1)+2*x 0-2*mass x)/2
  | 1 => (5*(x 0+x 2)+2*x 1-2*mass x)/2
  | 2 => (5*(x 1+x 3)+2*x 2-2*mass x)/2
  | 3 => (5*(x 2+x 4)+2*x 3-2*mass x)/2
  | _ => (5*(x 3+x 0)+2*x 4-2*mass x)/2
theorem rotation_inverse (p : Fin 5 → ℝ) : mix (coeff p) = p := by
  funext i
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with h|h|h|h|h <;> subst i <;> simp [mix,coeff,mass] <;> ring

theorem coefficient_mass (p : Fin 5 → ℝ) : mass (coeff p) = mass p := by
  simp only [mass,coeff]
  ring

theorem five_cycle_certificate (x : Fin 5 → ℝ) :
    961*(4*diagonals (mix x)-3*edges (mix x)) =
    104*squares x-7*(mass x)^2+892*diagonals x := by
  unfold mass squares diagonals edges mix
  ring

theorem gluing_cut (p : Fin 5 → ℝ) (hp : mass p=1) (h : ∀ i,0≤coeff p i) :
    (104*squares (coeff p)-7)/961 ≤ 4*diagonals p-3*edges p ∧
    0 < (104*squares (coeff p)-7)/961 := by
  let x := coeff p
  have m : mass x=1 := (coefficient_mass p).trans hp
  have cert := five_cycle_certificate x
  rw [show mix x=p from rotation_inverse p,m] at cert
  have off : 0≤diagonals x := by
    unfold diagonals
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (h 0) (h 2))
      (mul_nonneg (h 1) (h 3))) (mul_nonneg (h 2) (h 4))) (mul_nonneg (h 3) (h 0))) (mul_nonneg (h 4) (h 1))
  have sq : 1/5≤squares x := by
    unfold mass at m
    unfold squares
    nlinarith only [m,sq_nonneg (x 0 - 1/5),sq_nonneg (x 1 - 1/5),sq_nonneg (x 2 - 1/5),sq_nonneg (x 3 - 1/5),sq_nonneg (x 4 - 1/5)]
  change (104*squares x-7)/961 ≤ _ ∧ 0 < (104*squares x-7)/961
  constructor <;> linarith

theorem alternate_order :
    coeff (fun i => (match i with | 0 => 7 | 1 => 11 | 2 => 1 | 3 => 11 | _ => 1 : ℝ)/31) 3 = -15/31 := by
  norm_num [coeff,mass]

theorem interpolate (t : ℝ) :
    (1-t)^2/50+t^2/50+4*t*(1-t)/100=1/50 := by ring

/-- Two positive squares at distance eight can only be one and nine. -/
theorem square_gap (a b k : ℕ) (positive : 0<a) (lo : a*a+7=4*k) (hi : b*b=4*k+1) : k=2 := by
  have ab : a<b := by by_contra! h; nlinarith [Nat.mul_self_le_mul_self h]
  have prod : (b-a)*(b+a)=8 := by
    have d := Nat.sub_add_cancel ab.le
    nlinarith only [lo,hi,d,congrArg (fun n : ℕ => n*(b+a)) d]
  have small : a≤3 := by
    by_contra! h
    have bound : 9 ≤ b+a := by omega
    have inc : 1 ≤ b-a := by omega
    nlinarith only [Nat.mul_le_mul inc bound,prod]
  have bb : b≤4 := by
    by_contra! h
    have bound := Nat.mul_self_le_mul_self h
    have aa := Nat.mul_self_le_mul_self small
    nlinarith
  have ha : a=1 ∨ a=2 ∨ a=3 := by omega
  have hb : b=2 ∨ b=3 ∨ b=4 := by omega
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> omega
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.rotation_inverse
#print axioms SparseHalfSuite.PentagonGluing.coefficient_mass
#print axioms SparseHalfSuite.PentagonGluing.five_cycle_certificate
#print axioms SparseHalfSuite.PentagonGluing.gluing_cut
#print axioms SparseHalfSuite.PentagonGluing.alternate_order
#print axioms SparseHalfSuite.PentagonGluing.interpolate
#print axioms SparseHalfSuite.PentagonGluing.square_gap
