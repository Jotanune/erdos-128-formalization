import Main_SiteMoments
open Finset
namespace CheapCutTwoRoots
variable {X Y : Type} [Fintype X] [Fintype Y]

def avg {I : Type} [Fintype I] (w : I→ℝ) (f : I→ℝ) := ∑ i,w i*f i
def corr (p : X→ℝ) (F : X→Y→ℝ) (y z : Y) := avg p (fun b=>F b y*F b z)
def bias (q : Y→ℝ) (F : X→Y→ℝ) (b : X) := avg q (F b)
def xColor (F : X→Y→ℝ) (rootX : X) (rootY : Y) (b : X) := -(F b rootY * F rootX rootY)
def yColor (F : X→Y→ℝ) (rootX : X) (z : Y) := F rootX z

theorem swap {I J : Type} [Fintype I] [Fintype J] (p:I→ℝ) (q:J→ℝ) (f:I→J→ℝ) :
    avg p (fun i=>avg q (f i))=avg q (fun j=>avg p (fun i=>f i j)) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _;ring

theorem factor (p : X→ℝ) (f g : X→ℝ) :
    avg p (fun a=>avg p (fun b=>f a*g b))=avg p f*avg p g := by
  unfold avg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro b _;ring

omit [Fintype Y] in
/-- After fixing the sites y,z, both X roots integrate independently, giving exactly a square. -/
theorem signed_four_cycle (p : X→ℝ) (F : X→Y→ℝ) (y z : Y) :
    avg p (fun b=>avg p (fun a=>F b z * xColor F a y b * yColor F a z)) = -(corr p F y z)^2 := by
  unfold xColor yColor
  let f b:=F b y * F b z
  have exchange (b a : X) : F b z * -(F b y*F a y)*F a z = -(f b*f a) := by dsimp [f];ring
  simp_rw [exchange]
  have pull {I : Type} [Fintype I] (w : I→ℝ) (u : I→ℝ) : avg w (fun v=> -(u v))= -(avg w u) := by simp [avg]
  simp_rw [pull]
  rw [factor]
  change -(corr p F y z*corr p F y z)=_
  ring

/-- A nonmonochromatic edge has opposite signs, so two consecutive nonmonochromatic edges enforce equality of the endpoints. -/
theorem parity_cost {a b c : ℝ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) :
    1-a*c ≤ (1+a*b)+(1+b*c) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num

theorem weighted_traces {r e eps nc one two excess : ℝ}
    (rp : 0<r) (edge : r-4*e≤one) (path : r^2-8*e≤two)
    (disjoint : one+two/r≤nc+excess/r) (price : excess≤eps) :
    2*r-4*e-(8*e+eps)/r ≤ nc := by
  have p := div_le_div_of_nonneg_right path rp.le
  have q := div_le_div_of_nonneg_right price rp.le
  have mid : (r^2-8*e)/r = r-8*e/r := by field_simp;ring
  rw [mid] at p
  linarith only [edge,p,disjoint,q,add_div (8*e) eps r]

theorem signed_square_lower (s:ℝ) : 1-2*(1+s)≤s^2 ∧ 1-2*(1-s)≤s^2 := by
  constructor
  · nlinarith only [sq_nonneg (s+1)]
  · nlinarith only [sq_nonneg (s-1)]

end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.signed_four_cycle
#print axioms CheapCutTwoRoots.weighted_traces



