import Price.Trace
import Price.Runs

/- Only eight integer sums are needed for a field and a mark. In particular
   the edge and the two multiplier positions are kept disjoint. The last
   three sums are zero for an unmarked price. -/
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank
set_option maxHeartbeats 1600000

structure Vec (A : Type) where
  e : A
  d : A
  p : A
  w : A
  t : A
  m : A
  l : A
  r : A

def Vec.zero : Vec ℤ := ⟨0,0,0,0,0,0,0,0⟩
def Vec.add (a b : Vec ℤ) : Vec ℤ :=
  ⟨a.e+b.e,a.d+b.d,a.p+b.p,a.w+b.w,a.t+b.t,a.m+b.m,a.l+b.l,a.r+b.r⟩
def Vec.scale (k : ℤ) (a : Vec ℤ) : Vec ℤ :=
  ⟨k*a.e,k*a.d,k*a.p,k*a.w,k*a.t,k*a.m,k*a.l,k*a.r⟩
def Vec.dot (a b : Vec ℤ) : ℤ :=
  a.e*b.e + a.d*b.d + a.p*b.p + a.w*b.w + a.t*b.t + a.m*b.m + a.l*b.l + a.r*b.r

def rawQ (a : Weighting) (i : ℕ) : ℤ :=
  match a with
  | .one => 1
  | .square q => q.signed i
  | .matrix f => f.q.signed i
def rawX (a : Weighting) (i j : ℕ) : ℤ :=
  match a with
  | .matrix f => f.get f.X i j
  | _ => 0
def rawV (a : Weighting) (i j : ℕ) : ℤ :=
  match a with
  | .matrix f => f.get f.V i j
  | _ => 0

def vector (f : Field) (mark : ℕ) (s : Tile) : Vec ℤ :=
  let i := f.idmap.read s.x
  let j := f.idmap.read s.y
  let k := f.idmap.read s.z
  let l := f.idmap.read s.w
  let g : ℤ := f.g
  let x : ℤ := f.plus.read i
  let y : ℤ := f.plus.read j
  let a := x-g
  let b := y-g
  let u := f.weighting
  let W := rawQ u k * rawQ u l
  let M := if mark ≠ 0 ∧ s.x.testBit (mark-1) = true then x else 0
  let N := if mark ≠ 0 ∧ s.y.testBit (mark-1) = true then y else 0
  ⟨if s.xy then W*x*y else 0, W*(a+b), W*(a*b), W,
    g*g*rawX u k l + (a*b)*rawV u k l, W*(M+N), W*(a*N+b*M), W*(M*N)⟩

def statistics (f : Field) (mark : ℕ) (rs : List ℕ) : Vec ℤ :=
  rs.foldr (fun r z => Vec.add (Vec.scale (count r) (vector f mark (dec (value r)))) z) Vec.zero

noncomputable section
def Vec.atReal (a : Vec ℤ) (b : Vec ℝ) : ℝ :=
  a.e*b.e + a.d*b.d + a.p*b.p + a.w*b.w + a.t*b.t + a.m*b.m + a.l*b.l + a.r*b.r

theorem Vec.distribute (a b : Vec ℤ) (k : ℤ) (w : Vec ℝ) :
    (add (scale k a) b).atReal w = k*a.atReal w + b.atReal w := by
  simp only [atReal,add,scale,Int.cast_add,Int.cast_mul]; ring

theorem statistics_sum (f : Field) (mark : ℕ) (rs : List ℕ) (w : Vec ℝ) :
    (statistics f mark rs).atReal w =
     (rs.map fun r => (count r : ℝ)*(vector f mark (dec (value r))).atReal w).sum := by
  induction rs with
  | nil => simp [statistics,Vec.zero,Vec.atReal]
  | cons r rs ih =>
    rw [statistics,List.foldr_cons,Vec.distribute,Int.cast_natCast,← statistics,ih]
    simp

def b : ℝ := 23/1000
def S (u : Point) : ℝ := u.p.K / u.den
def T (u : Point) : ℝ := u.p.A / u.den
def U (u : Point) : ℝ := S u + 2*b
def V (g : ℝ) (u : Point) : ℝ := g * (u.anchor-4*b-2*b*(1-4*T u)/(1-2*T u)^2)
def R (u : Point) : ℝ := -2*b/(1-2*T u)^2

def coefficients (g : ℝ) (u : Point) : Vec ℝ :=
  if u.root = 0 then
    ⟨1,-2*g*S u,4*T u,-4*g^2*(u.p.c/u.den),2*(u.p.k/u.den),0,0,0⟩
  else
    ⟨1,-2*g*(u.anchor-4*b) + U u*V g u/S u, -8*b + U u^2/S u,
     -8*g^2*b + V g u^2/S u,0,V g u*R u/S u,U u*R u/S u,R u^2/S u⟩

theorem natQ (u : Weighting) (i : ℕ) : (rawQ u i:ℝ) = u.mkQ i := by
  cases u <;> simp [rawQ,Weighting.mkQ]
theorem natX (u : Weighting) (i j : ℕ) : (rawX u i j:ℝ) = u.firstM i j := by
  cases u <;> simp [rawX,Weighting.firstM]
theorem natV (u : Weighting) (i j : ℕ) : (rawV u i j:ℝ) = u.lastM i j := by
  cases u <;> simp [rawV,Weighting.lastM]

theorem y_linear (g : ℝ) (u : Point) (x m : ℝ) :
    g*u.y x m = U u*(g*x) + V g u + R u*(2*g*m) := by
  unfold Point.y Universal.Price.tangent U V R S T b
  ring

def assess (g W X Y e x y m n : ℝ) (c : Vec ℝ) : ℝ :=
  (4*g^2*W*e)*c.e + W*(g*x+g*y)*c.d + W*(g*x*(g*y))*c.p + W*c.w +
    (g*g*X + g*x*(g*y)*Y)*c.t + W*(2*g*m+2*g*n)*c.m +
    W*(g*x*(2*g*n)+g*y*(2*g*m))*c.l + W*((2*g*m)*(2*g*n))*c.r

theorem scalar (g W X Y e x y m n : ℝ) (u : Point) :
    4*g^2 * (W * u.polarized e x y m n + u.tax * ((X+x*y*Y)/2)) =
      assess g W X Y e x y m n (coefficients g u) := by
  unfold Point.polarized Point.tax coefficients
  by_cases h : u.root = 0
  · simp only [h,if_true,assess,T,S]; ring
  · simp only [h,if_false,assess]
    have he := congrArg₂ (· * ·) (y_linear g u x m) (y_linear g u y n)
    rw [show (23:ℝ)/1000 = b from rfl,show (u.p.K:ℝ)/u.den = S u from rfl]
    rw [← sub_eq_zero]
    have hm := congrArg (fun x : ℝ => W/(S u) * x) he
    rw [← sub_eq_zero] at hm
    convert hm using 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.statistics_sum
#print axioms L128.Bound23.Price.y_linear
