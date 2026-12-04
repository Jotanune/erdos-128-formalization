import Main_CyclePositive
import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.Cycle
open Regular Cuts
noncomputable section

theorem graph_TF (k : ℕ) (large : 2≤k) : R4Sphere.TF (adjacency (finRotate (2*k+1))) := by
  let I := Fin (2*k+1)
  let p := finRotate (2*k+1)
  have step (i j : I) (h : j=p i) :
      j.val=i.val+1 ∨ (i.val=2*k ∧ j.val=0) := by
    have next := coe_finRotate i
    rw [←h] at next
    by_cases last : i=Fin.last (2*k)
    · exact Or.inr ⟨congrArg Fin.val last,by simpa [last] using next⟩
    · exact Or.inl (by simpa [last] using next)
  let A := adjacency p
  have two {i j : I} (ij : j=p i) (ji : i=p j) : False := by
    rcases step _ _ ij with h|⟨h,h'⟩ <;> rcases step _ _ ji with t|⟨t,t'⟩ <;> omega
  have digits (i j : I) : A i j=0 ∨ A i j=1 := by
    by_cases a : j=p i <;> by_cases b : i=p j
    · exact (two a b).elim
    · right;simp only [A,adjacency,if_pos a,if_neg b,add_zero]
    · right;simp only [A,adjacency,if_neg a,if_pos b,zero_add]
    · left;simp only [A,adjacency,if_neg a,if_neg b,add_zero]
  have arcStep {i j : I} (non : A i j≠0) : j.val=i.val+1 ∨ (i.val=2*k ∧ j.val=0) ∨
      i.val=j.val+1 ∨ (j.val=2*k ∧ i.val=0) := by
    by_cases h : j=p i
    · exact (step _ _ h).elim Or.inl (fun w=>Or.inr (Or.inl w))
    · have h' : i=p j := by by_contra absent;simp [A,adjacency,h,absent] at non
      exact Or.inr (Or.inr (step _ _ h'))
  refine ⟨symmetry _,digits,fun i=>?_,fun i j l=>?_⟩
  · by_contra non
    rcases arcStep non with h|⟨h,g⟩|h|⟨h,g⟩ <;> omega
  · change A i j*A j l*A l i=0
    by_contra bad
    have a : A i j≠0 := fun h=>bad (by simp [h])
    have b : A j l≠0 := fun h=>bad (by simp [h])
    have c : A l i≠0 := fun h=>bad (by simp [h])
    rcases arcStep a with h|⟨h,h'⟩|h|⟨h,h'⟩ <;>
      rcases arcStep b with z|⟨z,z'⟩|z|⟨z,z'⟩ <;>
      rcases arcStep c with t|⟨t,t'⟩|t|⟨t,t'⟩ <;> omega

theorem cut_dominates {I : Type} [Fintype I] [DecidableEq I] {A : M I}
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (s : Finset I) :
    beta A w ≤ insideCost A w s := by
  have pos (v : V I) (v0 : ∀ i,0≤v i) : 0≤energy A v := by
    unfold energy R4Rounding.cost form row
    exact div_nonneg (sum_nonneg (fun i _=>mul_nonneg (v0 _) (sum_nonneg (fun j _=>mul_nonneg (nn i j) (v0 j))))) (by norm_num)
  have n t i : 0≤shore w t i := by unfold shore;split <;> first | exact hw.1 _ | rfl
  have big (t : Finset I) (h : (1/2:ℝ)≤∑ i,shore w t i) : beta A w≤energy A (shore w t) := by
    let m := ∑ i,shore w t i
    let k := (1/2)/m
    have mp : 0<m := lt_of_lt_of_le (by norm_num) h
    have k1 : k≤1 := (div_le_one mp).mpr h
    have bounds i : k*shore w t i≤shore w t i := mul_le_of_le_one_left (n t i) k1
    have k0 : 0≤k := div_nonneg (by norm_num) mp.le
    have half : (fun i=>k*shore w t i)∈halves w := by
      refine ⟨fun i=>⟨mul_nonneg k0 (n t i),(bounds i).trans ?_⟩,?_⟩
      · unfold shore;split <;> first | exact le_rfl | exact hw.1 i
      · rw [←mul_sum];exact div_mul_cancel₀ _ mp.ne'
    exact (beta_le hw half).trans (energy_mono nn (fun i=>mul_nonneg k0 (n t i)) bounds)
  have combined : (∑ i,shore w s i)+(∑ i,shore w sᶜ i)=1 := by
    have eq i : shore w s i+shore w sᶜ i=w i := by
      by_cases h : i∈s <;> simp [shore,h]
    rw [←sum_add_distrib,sum_congr rfl (fun i _=>eq i),hw.2]
  unfold insideCost
  by_cases first : 1/2≤∑ i,shore w s i
  · linarith [big s first,pos _ (n sᶜ)]
  · linarith [big sᶜ (by linarith),pos _ (n s)]

/-- Both ratios exceed any prescribed real number on a finite simple triangle-free cycle.
The cut statement quantifies over every cut, hence also the minimum one. -/
theorem unbounded (K : ℝ) : ∃ k : ℕ,2≤k ∧
    let I := Fin (2*k+1)
    let A := adjacency (finRotate (2*k+1))
    let w := uniform I
    R4Sphere.TF A ∧ 0<R4Sphere.sphereValue A w ∧
    K<beta A w/R4Sphere.sphereValue A w ∧ ∀ s,K < insideCost A w s/R4Sphere.sphereValue A w := by
  obtain ⟨k,large⟩ := exists_nat_gt (12*(max K 0)+2)
  have nnK := le_max_right K 0
  have Kcap := le_max_left K 0
  have k2 : 2≤k := by exact_mod_cast (show (2:ℝ)≤k by linarith)
  have kp : 0<k := by omega
  let I := Fin (2*k+1)
  let p := finRotate (2*k+1)
  let w := uniform I
  let A := adjacency p
  have tf := graph_TF k k2
  have loop (i : I) : p i≠i := by
    intro h
    have z := tf.diagonal i
    change adjacency p i i=0 at z
    simp [adjacency,h] at z
  have odd : Odd (Fintype.card I) := by simp [I]
  have low := odd_uniform_lower p loop odd
  have upper := cycle_cap k kp
  have qpos := positive_value k
  let q := R4Sphere.sphereValue A w
  have nrm : orderR I=2*(k:ℝ)+1 := by simp [orderR,I]
  change 1/(2*(orderR I)^2)≤beta A w at low
  rw [nrm] at low
  change q≤2/((2*(k:ℝ)+1)*(k:ℝ)^2) at upper
  have rk : (2:ℝ)≤k := by exact_mod_cast k2
  have arith : 4*max K 0*(2*(k:ℝ)+1)<(k:ℝ)^2 := by
    nlinarith only [mul_nonneg nnK (show 0≤(k:ℝ)-1 by linarith),
      mul_pos (show (0:ℝ)<k by linarith) (show (0:ℝ)<(k:ℝ)-12*max K 0 by linarith)]
  have strict : max K 0*(2/((2*(k:ℝ)+1)*(k:ℝ)^2))<1/(2*(2*(k:ℝ)+1)^2) := by
    have n : 0<2*(k:ℝ)+1 := by positivity
    rw [←mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_pos n (sub_pos.mpr arith)]
  have target : K*q<beta A w :=
    ((mul_le_mul_of_nonneg_right Kcap qpos.le).trans (mul_le_mul_of_nonneg_left upper nnK)).trans_lt (strict.trans_le low)
  refine ⟨k,k2,tf,qpos,(lt_div_iff₀ qpos).mpr target,fun s=>(lt_div_iff₀ qpos).mpr (target.trans_le ?_)⟩
  have nonneg i j : 0≤A i j := by
    rcases tf.entries i j with z|z
    · exact le_of_eq z.symm
    · change 0≤adjacency p i j
      rw [z];norm_num
  exact cut_dominates nonneg uniform_capacity s
end
end SparseHalfSuite.Cycle
#print axioms SparseHalfSuite.Cycle.graph_TF
#print axioms SparseHalfSuite.Cycle.cut_dominates
#print axioms SparseHalfSuite.Cycle.unbounded
