import Main_SmallFace
import Main_Cuts
open Finset R3Spectral
namespace SparseHalfSuite.DegreeReduction
open Minimum PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem residual_profile (E : I→I→Prop) [DecidableRel E] (ir : Irreflexive E)
    {w : V I} (hw : capacities w) (v : I) (small : w v<1/2) :
    ∃ r : V I,(∀ i,0≤r i) ∧ r v=0 ∧ (∀ i,r i+w v*atom v i≤w i) ∧
       (∑ i,r i)=1-2*w v ∧ row (matrixOf E) r v=max 0 (row (matrixOf E) w v-w v) := by
  classical
  let u := w v
  let N (i : I) := if E v i then w i else 0
  let C (i : I) := if i≠v ∧ ¬E v i then w i else 0
  let d := row (matrixOf E) w v
  have n0 i : 0≤N i := by dsimp [N];split <;> first | exact hw.1 _ | rfl
  have c0 i : 0≤C i := by dsimp [C];split <;> first | exact hw.1 _ | rfl
  have nsum : (∑ i,N i)=d := by simp [d,N,matrixOf,row,ite_mul]
  have partition i : C i+N i+u*atom v i=w i := by
    by_cases iv : i=v
    · subst i;simp [C,N,atom,ir v,u]
    · by_cases edge : E v i <;> simp [C,N,atom,iv,edge]
  have tot := Finset.sum_congr (s₁:=univ) rfl (fun i _=>partition i)
  simp only [sum_add_distrib,←mul_sum,hw.2,nsum] at tot
  have sv : ∑ i,atom v i=1 := by simp [atom]
  rw [sv,mul_one] at tot
  let make (a b : ℝ) (i : I) := a*N i+b*C i
  have basic {a b : ℝ} (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1) :
      (∀ i,0≤make a b i) ∧ make a b v=0 ∧ (∀ i,make a b i+u*atom v i≤w i) ∧
      (∑ i,make a b i)=a*d+b*(1-u-d) ∧ row (matrixOf E) (make a b) v=a*d := by
    refine ⟨fun i=>add_nonneg (mul_nonneg a0 (n0 i)) (mul_nonneg b0 (c0 i)),by simp [make,N,C,ir v],?_,?_,?_⟩
    · intro i
      dsimp [make]
      linarith only [mul_le_of_le_one_left (n0 i) a1,mul_le_of_le_one_left (c0 i) b1,partition i]
    · simp [make,sum_add_distrib,←mul_sum,nsum,show (∑ i,C i)=1-u-d by linarith]
    · have eq i : matrixOf E v i * make a b i=a*N i := by
        by_cases edge : E v i <;> simp [matrixOf,edge,make,C,N]
      simp only [row,eq,←mul_sum,nsum]
  have u0 : 0≤u := hw.1 v
  have half : u<1/2 := small
  by_cases high : u<d
  · have dp : 0<d := by linarith
    have le : u/d≤1 := (div_le_one dp).mpr high.le
    have nn := div_nonneg u0 dp.le
    obtain ⟨pos,zero,room,mass,degree⟩ := basic (a:=1-u/d) (b:=1) (by linarith) (by linarith) zero_le_one le_rfl
    refine ⟨_,pos,zero,room,?_,?_⟩
    · rw [mass];field_simp;ring
    · rw [degree,max_eq_right (sub_nonneg.mpr high.le)]
      field_simp
  · have du : d≤u := le_of_not_gt high
    have den : 0<1-u-d := by linarith
    let b := (1-2*u)/(1-u-d)
    have b0 : 0≤b := div_nonneg (by linarith) den.le
    have b1 : b≤1 := (div_le_one den).mpr (by linarith)
    obtain ⟨pos,zero,room,mass,degree⟩ := basic (a:=0) le_rfl zero_le_one b0 b1
    refine ⟨_,pos,zero,room,?_,?_⟩
    · rw [mass,zero_mul,zero_add];exact div_mul_cancel₀ _ den.ne'
    · change row (matrixOf E) (make 0 b) v=max 0 (d-u)
      rw [degree,zero_mul,max_eq_left (sub_nonpos.mpr du)]

theorem minimum_support_degree {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (minOrder : MinimalOrder (Fintype.card I))
    {w : V I} (hw : capacities w) {γ : ℝ} (gap : 0<γ) (bad : beta (matrixOf E) w=1/50+γ)
    (v : I) (positive : 0<w v) :
    2/25+(23/25)*w v+γ/w v≤row (matrixOf E) w v := by
  have hs : symm (matrixOf E) := fun i j=>by
    simp only [matrixOf,show E i j ↔ E j i from ⟨fun h=>sy h,fun h=>sy h⟩]
  have diag : matrixOf E v v=0 := by simp [matrixOf,ir v]
  have nn i j : 0≤matrixOf E i j := by unfold matrixOf;split <;> norm_num
  have h := light_site hw v diag (by linarith : 1/50<beta (matrixOf E) w)
  obtain ⟨r,r0,empty,limited,mass,cost⟩ := residual_profile E ir hw v h
  have restored := restore hs nn diag hw (w v) positive.le h r0 empty limited mass
    (fun p hp zero=>small_face sy ir tf minOrder hp v zero)
  rw [cost] at restored
  by_cases high : 0≤row (matrixOf E) w v-w v
  · rw [max_eq_right high] at restored
    exact Cuts.structural_degree positive bad restored
  · rw [max_eq_left (le_of_not_ge high),mul_zero,add_zero,bad] at restored
    have prod := mul_pos positive (show 0<1-w v by linarith)
    exfalso;nlinarith

end
end SparseHalfSuite.DegreeReduction
#print axioms SparseHalfSuite.DegreeReduction.residual_profile
#print axioms SparseHalfSuite.DegreeReduction.minimum_support_degree
