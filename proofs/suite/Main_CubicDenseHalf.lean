import Main_CubicDenseCut
import Main_CubicPartitions
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem dense_half (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    (dense : 49/200≤energy A a) : QuotaBound A a (1/2) (7/300) := by
  classical
  obtain ⟨X,Y,box,lo,hi,cheap⟩ := dense_cut A tf a law dense
  let y := ∑ i,Y i
  let q := 1-1/(2*y)
  have yp : 0<y := by change 1/2≤y at lo;linarith
  have inv : 1/(2*y)*(2*y)=1 := div_mul_cancel₀ _ (by positivity)
  have qy : (1-q)*y=1/2 := by dsimp [q];linarith only [inv]
  have q0 : 0≤q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by change 1/2≤y at lo;linarith))
  have qt : q≤1/6 := by
    have low : 5/6≤1/(2*y) := (le_div_iff₀ (by positivity)).mpr (by change y≤3/5 at hi;linarith)
    dsimp [q];linarith
  have q1 : q≤1 := by linarith
  let f : Fin 2→V I := ![fun i=>(1-q)*Y i,fun i=>X i+q*Y i]
  have all i : f 0 i+f 1 i=a i := by
    change (1-q)*Y i+(X i+q*Y i)=a i;linarith only [(box i).2.2]
  have total : (∑ i,X i)+y=1 := by dsimp [y];rw [←sum_add_distrib,←law.2];exact sum_congr rfl (fun i _=>(box i).2.2)
  have ex (w : V I) (w0 : ∀ i,0≤w i) : 0≤energy A w := by
    change 0≤(∑ i,w i*row A w i)/2
    exact div_nonneg (sum_nonneg (fun i _=>mul_nonneg (w0 i) (Deletion.nonnegative_degree A tf w w0 i).1)) (by norm_num)
  have ex0 := ex X (fun i=>(box i).1)
  have ey0 := ex Y (fun i=>(box i).2.1)
  have mantel := Deletion.mantel_weighted A tf a law.1;rw [law.2] at mantel
  have μ : energy A a≤1/4 := by linarith only [mantel]
  have split := R4Rounding.splitCost A tf.symmetry X Y 1 1
  have restore : (fun i=>1*X i+1*Y i)=a := by funext i;simpa only [one_mul] using (box i).2.2
  rw [restore] at split
  change energy A a=1^2*energy A X+1^2*energy A Y+1*1*form A X Y at split
  have low : energy A (f 0)=(1-q)^2*energy A Y := R4Rounding.costScale A Y (1-q)
  have high : energy A (f 1)=energy A X+q^2*energy A Y+q*form A X Y := by
    simpa [f,energy] using R4Rounding.splitCost A tf.symmetry X Y 1 q
  have quote : energy A (f 0)+energy A (f 1)≤7/150 := by
    rw [low,high]
    have v := congrArg (fun m : ℝ=>q*m) split
    dsimp only at v
    have extra := mul_nonneg (mul_nonneg q0 (sub_nonneg.mpr q1)) ey0
    have pay := mul_le_mul_of_nonneg_left μ q0
    nlinarith only [v,extra,pay,cheap,qt,mul_nonneg q0 ex0,mul_nonneg q0 ey0]
  have parts : Parts A a 2 (7/150) := by
    refine ⟨f,?_,?_,?_,?_⟩
    · intro s i;fin_cases s
      · exact mul_nonneg (sub_nonneg.mpr q1) (box i).2.1
      · exact add_nonneg (box i).1 (mul_nonneg q0 (box i).2.1)
    · intro i;simpa [Fin.sum_univ_two] using all i
    · intro s;fin_cases s
      · change (∑ i,(1-q)*Y i)=1/2;rw [←mul_sum];exact qy
      · change (∑ i,(X i+q*Y i))=1/2;rw [sum_add_distrib,←mul_sum]
        change (∑ i,X i)+q*y=1/2;linarith only [total,qy]
    · simpa only [Fin.sum_univ_two] using quote
  convert parts_quota (by decide : 0<2) parts using 1;norm_num
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.dense_half
