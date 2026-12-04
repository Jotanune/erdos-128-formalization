import Main_CheapCuts
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cross_polynomial {x i a : ℝ} (low : 3/8≤x) (high : x<1/2)
    (floor : 3/100 ≤ i) (budget : i≤1/30) (capacity : a<1/2) (cross : 5*i≤x*a)
    (buy : (1/50)*(1/2-x)≤(1/2-a)*(i-2*(1/50)+x*(1/2-x)/2)) : False := by
  let h := 1/2-x
  let D := i-2*(1/50)+x*h/2
  have hp : 0<h := by dsimp [h];linarith
  have xp : 0<x := by linarith
  have sp : 0<1/2-a := by linarith
  have dp : 0<D := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<1/50) hp) buy) sp.le
  have first : 0≤x/2-5*i := by nlinarith only [cross,mul_pos xp sp]
  have estimate := mul_le_mul_of_nonneg_left buy xp.le
  have p := mul_le_mul_of_nonneg_right (show x*(1/2-a)≤x/2-5*i by nlinarith only [cross]) dp.le
  have envelope := mul_le_mul (show x/2-5*i≤x/2-3/20 by linarith)
    (show D≤x*h/2-1/150 by dsimp [D];linarith) dp.le (show 0≤x/2-3/20 by linarith)
  let z := x-43/100
  have zmin : -(11/200)≤z := by dsimp [z];linarith
  have pos := mul_nonneg (sq_nonneg z) (show 0≤41/400+z/4 by linarith)
  have f : x*h/50-(x/2-3/20)*(x*h/2-1/150)=137/2400000+(37/120000)*z+z^2*(41/400+z/4) := by dsimp [z,h];ring
  change x*((1/50)*h)≤x*((1/2-a)*D) at estimate
  nlinarith only [estimate,p,envelope,f,zmin,pos]

theorem degree_density (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (bad : 1/50≤beta (matrixOf E) w) :
    energy (matrixOf E) w≤1/5 := by
  have whole : shore w univ=w := by funext t;simp [shore]
  have one (i : I) : row (matrixOf E) w i≤2/5 := by
    have h := trace_bound E sy ir tf ext hw univ bad i
    rwa [whole] at h
  have le := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (one i) (hw.1 i))
  rw [←sum_mul,hw.2] at le
  change (∑ i,w i*row (matrixOf E) w i)/2≤1/5
  linarith only [le]

theorem physical_cross {x a C i u j B : ℝ} (xp : 0<x) (hi : x<1/2) (aCap : a≤2/5)
    (budget : i≤1/30) (floor : 3/100 < i) (cross : 5*i≤C) (average : C≤x*a) (split : u+j=i)
    (violation : 1/50<B) (completion : B≤u+x*(1/2-x)/2)
    (buy : B*(1+(1/2-x)/(1/2-a))≤j) : False := by
  have xlo : 3/8≤x := by nlinarith only [mul_le_mul_of_nonneg_left aCap xp.le,cross,average,floor]
  have sp : 0<1/2-a := by linarith
  have hp : 0<1/2-x := by linarith
  have cost := mul_le_mul_of_nonneg_right violation.le (show 0≤1+(1/2-x)/(1/2-a) by positivity)
  have prod := mul_le_mul_of_nonneg_right (cost.trans buy) sp.le
  have id : (1/50)*(1+(1/2-x)/(1/2-a))*(1/2-a)=(1/50)*(1/2-a)+(1/50)*(1/2-x) := by
    generalize e : (1/2:ℝ)-a=s at sp ⊢
    field_simp;ring
  rw [id] at prod
  have upper : j ≤ i-1/50+x*(1/2-x)/2 := by linarith
  have aux := mul_le_mul_of_nonneg_right upper sp.le
  exact cross_polynomial xlo hi floor.le budget (by linarith) (cross.trans average) (by nlinarith only [prod,aux])
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cross_polynomial
#print axioms SparseHalfSuite.Cuts.degree_density
#print axioms SparseHalfSuite.Cuts.physical_cross
