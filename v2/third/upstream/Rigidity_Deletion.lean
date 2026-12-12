import R3_Extremum
import R3_Arcsine
namespace SparseHalfSuite.Deletion
noncomputable section

def P (e : ℝ) := 9/400-3*e/20-3*e^2/4
theorem purchase (e : ℝ) :
    (1/5)*(1/10-e)+e*(1/10-e)+(1/10-e)^2/4 = P e := by unfold P;ring
theorem tangent (e m : ℝ) : P m+(-3/20-3*m/2)*(e-m)-P e=3*(e-m)^2/4 := by unfold P;ring
theorem jensen_identity (a : ℝ) :
    3*a/4-1/100+P (5*a/2) = 1/50-(75/64)*(2*a-2/25)^2 := by unfold P;ring

def polynomial (a b r : ℝ) := 8*a^2*b^2-24*a*b^3-4*b^4+4*a*b^2-8*a*b*r
  +12*b^3-4*b^2*r-3*b^2+6*b*r-3*r^2

theorem polynomial_endpoint {a b r : ℝ} (hb : 0≤b) (ha : a≤b) (hr : r≤b*(1-a-b)) :
    polynomial a b r ≤ polynomial a b (b*(1-a-b)) := by
  let k := b*(1-a-b)
  have f : polynomial a b k - polynomial a b r = (k-r)*(2*b*(b-a))+3*(k-r)^2 := by
    unfold polynomial;dsimp [k];ring
  nlinarith only [f,mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (by positivity : 0≤2*b) (sub_nonneg.mpr ha)),sq_nonneg (k-r)]

theorem endpoint_value (b : ℝ) :
    polynomial (2/5) b (b*(1-2/5-b)) =
      16*b^2*(1/50-(b-2/5)/10-3*(b-2/5)^2/16) := by unfold polynomial;ring
theorem first_branch (b : ℝ) :
    (b-2/5)/10+b*(1/2-b)/2 = 1/50-(b-2/5)/20-(b-2/5)^2/2 := by ring

theorem bracket : (0:ℝ)<7/16-13/70*(2+(17/29)^2) := by norm_num

theorem five_classes (t : Fin 5 → ℝ) (M : ℝ) (nonneg : 0≤M)
    (bound : 1/50 ≤ 1/50-((t 0+t 1-2/5)^2+(t 1+t 2-2/5)^2+(t 2+t 3-2/5)^2+
        (t 3+t 4-2/5)^2+(t 4+t 0-2/5)^2)/10-M/5*(7/16-13/70*(2+(17/29)^2))) :
    M=0 ∧ ∀ i,t i=1/5 := by
  have prod := mul_nonneg (show 0≤M/5 by linarith) bracket.le
  have s (i j : Fin 5) := sq_nonneg (t i+t j-2/5)
  have bound' := bound
  norm_num at bound'
  have m : M=0 := by linarith [s 0 1,s 1 2,s 2 3,s 3 4,s 4 0]
  have z : (t 0+t 1-2/5)^2+(t 1+t 2-2/5)^2+(t 2+t 3-2/5)^2+
      (t 3+t 4-2/5)^2+(t 4+t 0-2/5)^2=0 := by
    linarith [s 0 1,s 1 2,s 2 3,s 3 4,s 4 0]
  have vanish (a : ℝ) (hh : a^2≤0) : a=0 := by nlinarith only [hh,sq_nonneg a]
  have e01 : t 0+t 1-2/5=0 := vanish _ (by linarith only [z,s 1 2,s 2 3,s 3 4,s 4 0])
  have e12 : t 1+t 2-2/5=0 := vanish _ (by linarith only [z,s 0 1,s 2 3,s 3 4,s 4 0])
  have e23 : t 2+t 3-2/5=0 := vanish _ (by linarith only [z,s 0 1,s 1 2,s 3 4,s 4 0])
  have e34 : t 3+t 4-2/5=0 := vanish _ (by linarith only [z,s 0 1,s 1 2,s 2 3,s 4 0])
  have e40 : t 4+t 0-2/5=0 := vanish _ (by linarith only [z,s 0 1,s 1 2,s 2 3,s 3 4])
  refine ⟨m,fun i=>?_⟩
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with h|h|h|h|h <;> subst i <;> linarith

theorem missing_edges {g a z H : ℝ} (hg : 23/25 ≤ g) (ha : a≤379/1000) (hz : 0≤z)
    (bound : 0 ≤ g/10-2*g^2/25-23/1000 - (g-a-1/2)*z/4 - (1/2-a)*H/(g+5*z)) :
    H < 49/5000 := by
  let δ := g/10-2*g^2/25-23/1000
  let c := (g-a-1/2)/4
  have c0 : 0≤c := by dsimp [c];linarith
  have cmin : 41/4000≤c := by dsimp [c];linarith
  have deltaBound : δ ≤ 161/125000 := by dsimp [δ];nlinarith only [sq_nonneg (g-23/25),hg]
  have slope : 5*δ≤g*c := by
    have := mul_le_mul hg cmin (by norm_num : (0:ℝ)≤41/4000) (by linarith : 0≤g)
    linarith
  have den : 0<g+5*z := by linarith
  have B : (1/2-a)*H/(g+5*z) ≤ δ-c*z := by dsimp [δ,c];linarith
  have h := (div_le_iff₀ den).mp B
  have charged : (1/2-a)*H≤g*δ := by
    nlinarith only [h,mul_le_mul_of_nonneg_right slope hz,mul_nonneg c0 (sq_nonneg z)]
  have gdelta : g*δ≤3703/3125000 := by
    dsimp [δ]
    have cub := mul_nonneg (sq_nonneg (g-23/25)) (sub_nonneg.mpr hg)
    nlinarith only [cub,sq_nonneg (g-23/25),hg]
  by_contra! hbad
  have := mul_le_mul (show 121/1000≤1/2-a by linarith) hbad (by norm_num) (by linarith : 0≤1/2-a)
  linarith

theorem overlap {u : ℝ} (u0 : 0≤u) :
    Real.sqrt u/70 + (8/625)*u*(1-u)<3/200 := by
  have root := Real.sq_sqrt u0
  have rt : Real.sqrt u ≤ (1+u)/2 := by nlinarith [sq_nonneg (Real.sqrt u-1)]
  nlinarith only [rt,sq_nonneg (u-349/448)]

theorem small_overlap {u h : ℝ} (u0 : 0≤u) (u1 : u≤1/2) (h0 : 0≤h) (h1 : h≤2/25) :
    Real.sqrt u/70+h^2/2 < 3/200 := by
  have root := Real.sq_sqrt u0
  have rt : Real.sqrt u ≤ (1+u)/2 := by nlinarith [sq_nonneg (Real.sqrt u-1)]
  have hh := mul_nonneg (sub_nonneg.mpr h1) (show 0≤2/25+h by linarith)
  nlinarith
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.purchase
#print axioms SparseHalfSuite.Deletion.tangent
#print axioms SparseHalfSuite.Deletion.jensen_identity
#print axioms SparseHalfSuite.Deletion.polynomial_endpoint
#print axioms SparseHalfSuite.Deletion.endpoint_value
#print axioms SparseHalfSuite.Deletion.first_branch
#print axioms SparseHalfSuite.Deletion.bracket
#print axioms SparseHalfSuite.Deletion.five_classes
#print axioms SparseHalfSuite.Deletion.missing_edges
#print axioms SparseHalfSuite.Deletion.overlap
#print axioms SparseHalfSuite.Deletion.small_overlap
