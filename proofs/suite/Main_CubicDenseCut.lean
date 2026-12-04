import Main_CubicShortBound
import Rigidity_WeightedMantel
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem dense_cut (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    (dense : 49/200≤energy A a) : ∃ X Y : V I,
    (∀ i,0≤X i ∧ 0≤Y i ∧ X i+Y i=a i) ∧
    1/2≤∑ i,Y i ∧ (∑ i,Y i)≤3/5 ∧ energy A X+energy A Y≤49/10000 := by
  classical
  haveI : Nonempty I := by
    by_contra! h
    letI : IsEmpty I := ⟨fun i=>h ⟨i⟩⟩
    have bad := law.2;simp at bad
  let d := row A a
  let e v := neighborField A a d v
  obtain ⟨v,_,major⟩ := exists_max_image (univ : Finset I) e univ_nonempty
  have avg := average_cap a law e (e v) (fun i _=>major i (mem_univ _))
  have norm : average a e=average a (fun i=>(d i)^2) := by
    change (∑ i,a i*neighborField A a d i)=_
    rw [neighbor_expectation A tf.symmetry];change (∑ i,a i*d i*d i)=∑ i,a i*(d i)^2
    apply sum_congr rfl;intro i _;ring
  have variance := square_of_mean a d law
  let μ := energy A a
  have der : average a d=2*μ := by change (∑ i,a i*d i)=2*((∑ i,a i*d i)/2);ring
  rw [der] at variance;rw [norm] at avg
  have edge : 4*μ^2≤e v := by nlinarith only [variance,avg]
  let S := neighborMass A a v
  let R i := a i-S i
  have box i : 0≤S i ∧ S i≤a i := by
    rcases tf.entries v i with b|b <;> simp [S,neighborMass,b,law.1 i]
  have r0 i : 0≤R i := sub_nonneg.mpr (box i).2
  let m := ∑ i,S i
  have mr : (∑ i,R i)=1-m := by dsimp [R,m];rw [sum_sub_distrib,law.2]
  have es : energy A S=0 := neighbor_zero A tf a v
  have pair := residual_energy A tf a v
  have er : energy A R=μ-e v := pair.1
  have cross : form A S R=e v := pair.2
  have deg : ∀ i j,A i j≤1 := by intro i j;rcases tf.entries i j with b|b <;> simp [b]
  have product := form_bound deg (fun i=>(box i).1) r0
  rw [cross,mr] at product
  change e v≤m*(1-m) at product
  have rho : 49/200≤μ := dense
  have big : 6/25<e v := by nlinarith only [edge,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤49/200) rho 2]
  have lo : 2/5≤m := by
    by_contra! small
    nlinarith only [product,big,mul_nonneg (show 0≤2/5-m by linarith) (show 0≤3/5-m by linarith)]
  have hi : m≤3/5 := by
    by_contra! large
    nlinarith only [product,big,mul_nonneg (show 0≤m-2/5 by linarith) (show 0≤m-3/5 by linarith)]
  have cheap : energy A R≤49/10000 := by
    have quad := mul_nonneg (show 0≤μ-49/200 by linarith) (show 0≤4*μ+4*(49/200)-1 by linarith)
    nlinarith only [er,edge,quad]
  by_cases side : m≤1/2
  · exact ⟨S,R,fun i=>⟨(box i).1,r0 i,by dsimp [R];ring⟩,by rw [mr];linarith,by rw [mr];linarith,by rw [es,zero_add];exact cheap⟩
  · exact ⟨R,S,fun i=>⟨r0 i,(box i).1,by dsimp [R];ring⟩,le_of_not_ge side,hi,by rw [es,add_zero];exact cheap⟩
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.dense_cut
