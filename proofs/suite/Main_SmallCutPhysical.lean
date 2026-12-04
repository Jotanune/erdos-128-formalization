import Main_SmallCutMoment
import Main_CheapCuts
import Rigidity_ExteriorIndependent
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem small_cut_stability (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (published : DiscreteCompletion) {w : V I}
    (hw : capacities w) (S : Finset I) (smaller : value w S≤1/2)
    (cap : insideCost (matrixOf E) w S≤401/10000) :
    beta (matrixOf E) w≤3/125+(43/100)*max 0 (insideCost (matrixOf E) w S-1/25) := by
  by_contra! violation
  let A := matrixOf E
  let X := shore w S
  let Y := shore w Sᶜ
  let x := value w S
  let y := 1-x
  let j := energy A Y
  let u := energy A X
  have tr := matrix_triangle E sy ir tf
  have nn i j : 0≤A i j := by rcases tr.entries i j with v|v <;> simp [A,v]
  have x0 := shore_nonneg hw S
  have y0 := shore_nonneg hw Sᶜ
  have u0 : 0≤u := div_nonneg (nonnegative_form A nn X X x0 x0) (by norm_num)
  let i := insideCost A w S
  have cut : u+j≤401/10000 := cap
  have mx : (∑ i,X i)=x := by simp [X,x,value,shore]
  have my : (∑ i,Y i)=y := by
    have eq := congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
    change (∑ i,(X i+Y i))=∑ i,w i at eq;rw [sum_add_distrib,hw.2,mx] at eq
    dsimp [y];linarith
  change x≤1/2 at smaller
  change 3/125+(43/100)*max 0 (i-1/25)<beta A w at violation
  have bad : 3/125<beta A w := by linarith only [violation,le_max_left 0 (i-1/25)]
  have upper : x<1/2 := by
    by_contra! no
    have eq := le_antisymm smaller no
    have bound := cut_lottery A tr.symmetry hw S mx smaller
    rw [eq] at bound
    norm_num at bound
    change insideCost A w S≤401/10000 at cap
    linarith
  have big : 1/2<y := by dsimp [y];linarith
  have yp : 0<y := by linarith
  have lower : 1/3≤x := by
    by_contra! short
    have prop := proportional_shore A tr.symmetry hw Sᶜ my big.le bad.le
    change 4*(3/125)*y^2≤j at prop
    have m : 0≤y-2/3 := by dsimp [y];linarith
    nlinarith only [prop,cut,u0,mul_nonneg m (by linarith : 0≤y+2/3)]
  have restore := shore_envelope sy ir tf hw published S (x:=x) rfl lower smaller
  change beta A w≤u+cutEnvelope x at restore
  have jcap := small_cut_density (x:=x) (j:=j) (by linarith) (by linarith)
  let ν i := Y i/y
  have law : capacities ν := ⟨fun i=>div_nonneg (y0 i) yp.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ yp.ne']⟩
  have split : (fun i=>X i+y*ν i)=w := by
    rw [←shore_decomposition w S];funext i
    change X i+y*(Y i/y)=X i+Y i
    field_simp
  have normalized : y^2*energy A ν=j := by
    have orig : (fun i=>y*ν i)=Y := by funext i;dsimp [ν];field_simp
    have bill := R4Rounding.costScale A ν y
    change energy A (fun i=>y*ν i)=y^2*energy A ν at bill
    rw [orig] at bill;exact bill.symm
  have budget : energy A ν≤203/2000 := by
    apply (le_of_mul_le_mul_left _ (sq_pos_of_pos yp))
    rw [normalized,mul_comm];exact jcap
  let b := beta A w
  have pure := pure_shore_price A tr X ν x0 law (T:=b) bad.le big (by rw [mx];dsimp [y];ring) (by rw [split]) budget
  have main := mul_le_mul_of_nonneg_right pure yp.le
  have fy : 1-y=x := by dsimp [y];ring
  rw [fy,show y*x*energy A ν*y=x*(y^2*energy A ν) by ring,normalized] at main
  have xx : 0<x := by linarith
  have keep : b+j ≤ i+cutEnvelope x := by change b+j≤(u+j)+cutEnvelope x;linarith only [restore]
  have finish := mul_le_mul_of_nonneg_left keep xx.le
  dsimp [y] at main
  have cubic : b≤x*(i+cutEnvelope x) := by nlinarith only [main,finish]
  have short : x<43/100 := by
    by_contra! large
    have high : ¬x≤3/8 := by linarith
    rw [cutEnvelope,if_neg high] at cubic
    have ic := mul_le_mul_of_nonneg_left cap xx.le
    change x*i≤x*(401/10000) at ic
    have rem := mul_nonneg (show 0≤x-43/100 by linarith)
      (show 0≤x^2/2-(7/200)*x-1103/20000 by nlinarith only [large,sq_nonneg (x-43/100)])
    change 3/125<b at bad
    nlinarith only [cubic,ic,bad,large,rem]
  have over := le_max_right 0 (i-1/25)
  have pay := mul_le_mul_of_nonneg_left over xx.le
  have rate := mul_le_mul_of_nonneg_right short.le (le_max_left 0 (i-1/25))
  change _<b at violation
  nlinarith only [violation,cubic,small_cut_price lower,pay,rate]

theorem one_twenty_fifth_cut (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (published : DiscreteCompletion) {w : V I}
    (hw : capacities w) (S : Finset I) (smaller : value w S≤1/2)
    (cap : insideCost (matrixOf E) w S≤1/25) : beta (matrixOf E) w≤3/125 := by
  have bound := small_cut_stability E sy ir tf published hw S smaller (cap.trans (by norm_num))
  simpa only [max_eq_left (sub_nonpos.mpr cap),mul_zero,add_zero] using bound
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.one_twenty_fifth_cut

#print axioms SparseHalfSuite.Cuts.small_cut_stability
