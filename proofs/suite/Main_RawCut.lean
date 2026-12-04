import Main_TraceConversion
import Rigidity_FiberWindow
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem trace_bound (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (S : Finset I)
    (bad : 1/50≤beta (matrixOf E) w) (v : I) : row (matrixOf E) (shore w S) v≤2/5 := by
  let t := S.filter (E v)
  have ind : Independent E t := by
    intro i hi j hj ed
    exact tf v i j (mem_filter.mp hi).2 ed (sy (mem_filter.mp hj).2)
  have price := stable_pair E sy ir tf ext hw bad t ind
  have eq : row (matrixOf E) (shore w S) v=value w t := by
    have term i : matrixOf E v i*shore w S i=(if i∈t then w i else 0) := by
      by_cases inside : i∈S <;> by_cases edge : E v i <;> simp [matrixOf,shore,t,inside,edge]
    simp only [row,term,sum_ite_mem,univ_inter,value]
  exact eq.trans_le price

theorem raw_conversion (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (X Y : V I) (X0 : ∀ i,0≤X i) (Y0 : ∀ i,0≤Y i) (split : ∀ i,w i=X i+Y i)
    (v : I) {y h a : ℝ} (my : ∑ i,Y i=y) (balance : y=1/2+h) (hp : 0<h)
    (ma : row A Y v=a) (short : a<1/2) (room : h≤a) :
    let b := beta A w
    let j := energy A Y
    let u := energy A X
    let G := y+h+h^2/(1/2-a)
    2*b*G≤j ∧ 2*b*G≤y*(u+j)+h*form A Y X ∧ b*(1+h/(1/2-a))≤j := by
  let n := neighborMass A Y v
  let r i := Y i-n i
  have massN : (∑ i,n i)=a := ma
  have massR : (∑ i,r i)=y-a := by simp [r,sum_sub_distrib,my,massN]
  have r0 i : 0≤r i := by rcases tf.entries v i with eq|eq <;> simp [r,n,neighborMass,eq,Y0 i]
  have nn i j : 0≤A i j := by rcases tf.entries i j with eq|eq <;> simp [eq]
  have J0 : 0≤energy A r := div_nonneg (nonnegative_form A nn r r r0 r0) (by norm_num)
  apply four_purchases (a:=a) (h:=h) (n:=y-a) (s:=1/2-a) (z:=form A n X) hp
    (by linarith) room (by ring) (by linarith) (by ring) J0
  intro p q p0 p1 q0 q1 quota
  have pair := trace_purchase A tf hw X Y X0 Y0 split v p q p0 p1 q0 q1
  apply pair;change p*(∑ i,n i)+q*(∑ i,r i)=1/2;rw [massN,massR];exact quota

theorem small_mean {x i C B : ℝ} (lo : 3/8≤x) (hi : x<1/2) (budget : i≤3/100)
    (light : C≤x*(1/2-x))
    (lottery : B≤(i+2*(1/2-x)*(i+C))/(2*(1+2*(1/2-x))^2)) : B<1/50 := by
  let h := 1/2-x
  let y := 1-x
  have yp : 0<y := by dsimp [y];linarith
  have hp : 0<h := by dsimp [h];linarith
  have cover : x*h≤(3/40)*y := by
    dsimp [h,y];nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0≤x-1/5 by linarith)]
  have norm : h≤y/5 := by dsimp [h,y];linarith
  have cost : B*(4*y^2) ≤ i*y+h*C := by
    have d : 0<2*(1+2*(1/2-x))^2 := by positivity
    have le := (le_div_iff₀ d).mp lottery
    dsimp [y,h];nlinarith only [le]
  have extra := mul_le_mul_of_nonneg_left light hp.le
  have offset := mul_le_mul_of_nonneg_right cover hp.le
  have normProd := mul_le_mul_of_nonneg_left norm (show 0≤(3/40)*y by positivity)
  have size := mul_le_mul_of_nonneg_right budget yp.le
  have strong : 3/100*y≤(3/50)*y^2 := by
    have g : 0≤y-1/2 := by dsimp [y];linarith
    nlinarith only [mul_nonneg yp.le g]
  apply lt_of_le_of_lt (b:=(3/200)+(3/800))
  · apply le_of_mul_le_mul_right (a:=4*y^2) _ (by positivity)
    dsimp only [h] at extra;dsimp only [h] at offset normProd cost
    nlinarith only [cost,extra,offset,normProd,size,strong]
  · norm_num
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.trace_bound
#print axioms SparseHalfSuite.Cuts.raw_conversion
#print axioms SparseHalfSuite.Cuts.small_mean
