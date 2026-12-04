import Main_Cuts
import Main_SphericalHalf
open Finset R3Spectral
namespace SparseHalfSuite.OddRepair
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def moment (w u : V I) := ∑ i,w i*u i
def defect (A : M I) (w u : V I) := ∑ i,w i*row A w i*(1-(u i)^2)

theorem repair_nonnegative (A : M I) (sy : symm A) {w : V I} (hw : capacities w) (u : V I)
    (box : ∀ i,-1≤u i ∧ u i≤1) (nonnegative : 0≤moment w u) :
    8*(1+moment w u)^2*beta A w≤R4Sphere.en A w u+defect A w u+2*form A w w*moment w u := by
  let z (i : I) := w i*u i
  let s (i : I) := (1/2:ℝ)*w i+(1/2:ℝ)*z i
  let t (i : I) := (1/2:ℝ)*w i+(-1/2:ℝ)*z i
  let m := moment w u
  have sp i : 0≤s i := by
    have := mul_nonneg (hw.1 i) (show 0≤1+u i by linarith [(box i).1])
    dsimp [s,z];linarith
  have tp i : 0≤t i := by
    have := mul_nonneg (hw.1 i) (show 0≤1-u i by linarith [(box i).2])
    dsimp [t,z];linarith
  have ms : (∑ i,s i)=(1+m)/2 := by simp [s,sum_add_distrib,←mul_sum,hw.2,m,moment,z];ring
  have mt : (∑ i,t i)=(1-m)/2 := by simp [t,sum_add_distrib,←mul_sum,hw.2,m,moment,z];ring
  have join : (fun i=>s i+t i)=w := by funext i;dsimp [s,t];ring
  have cap := (Cuts.lottery A sy s t m nonnegative sp tp ms mt).2.2.2
  rw [join] at cap
  have T := (le_div_iff₀ (show 0<2*(1+m)^2 by positivity)).mp cap
  have es := R4Rounding.splitCost A sy w z (1/2) (1/2)
  have et := R4Rounding.splitCost A sy w z (1/2) (-1/2)
  change energy A s=_ at es
  change energy A t=_ at et
  have total : R4Sphere.en A w u+defect A w u=form A z z+form A w w := by
    unfold R4Sphere.en defect form
    have cancel (i : I) : w i*row A w i*(u i)^2+w i*row A w i*(1-(u i)^2)=w i*row A w i := by ring
    change ((∑ i,z i*row A z i)+_)+_=(∑ i,z i*row A z i)+_
    rw [add_assoc,←sum_add_distrib,sum_congr rfl (fun i _=>cancel i)]
  rw [total]
  change 8*(1+m)^2*beta A w≤form A z z+form A w w+2*form A w w*m
  rw [es,et] at T
  unfold energy R4Rounding.cost at T;nlinarith only [T]

theorem physical_repair (A : M I) (sy : symm A) {w : V I} (hw : capacities w) (u : V I)
    (box : ∀ i,-1≤u i ∧ u i≤1) :
    8*(1+|moment w u|)^2*beta A w≤R4Sphere.en A w u+defect A w u+2*form A w w*|moment w u| := by
  by_cases m : 0≤moment w u
  · rw [abs_of_nonneg m];exact repair_nonnegative A sy hw u box m
  let v (i : I) := -u i
  have mv : moment w v= -moment w u := by simp [moment,v,Finset.sum_neg_distrib]
  have bv i : -1≤v i ∧ v i≤1 := by dsimp [v];constructor <;> linarith [(box i).1,(box i).2]
  have paid := repair_nonnegative A sy hw v bv (by rw [mv];linarith)
  have same : R4Sphere.en A w v=R4Sphere.en A w u := by
    simp [R4Sphere.en,v,form,row,sum_neg_distrib]
  have defeq : defect A w v=defect A w u := by simp [defect,v]
  rwa [mv,same,defeq,←abs_of_nonpos (le_of_not_ge m)] at paid

end
end SparseHalfSuite.OddRepair
#print axioms SparseHalfSuite.OddRepair.repair_nonnegative
#print axioms SparseHalfSuite.OddRepair.physical_repair
