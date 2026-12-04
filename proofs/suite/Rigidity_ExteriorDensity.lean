import Rigidity_WeightedMantel
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- A triangle-free exterior with an independent part of at least half the mass. -/
theorem exterior_density (A : M I) (tf : R4Sphere.TF A) (a b : V I)
    (a0 : ∀ i,0≤a i) (b0 : ∀ i,0≤b i) (ind : energy A a=0)
    (heavy : (∑ i,b i)≤∑ i,a i) : energy A (fun i=>a i+b i)≤(∑ i,a i)*∑ i,b i := by
  classical
  let x := ∑ i,a i
  let y := ∑ i,b i
  let d := row A b
  let g i := x-row A a i
  have g0 i : 0≤g i := sub_nonneg.mpr (nonnegative_degree A tf a a0 i).2
  have y0 : 0≤y := sum_nonneg (fun i _=>b0 i)
  by_cases xp : 0<x
  · have term i j : A i j*b j*x≤A i j*b j*(g i+g j) := by
      rcases tf.entries i j with z|one
      · simp [z]
      · simp only [one,one_mul];apply mul_le_mul_of_nonneg_left _ (b0 j)
        have h := edge_mass A tf a a0 one
        dsimp [g,x];linarith
    have localB i : d i*x≤d i*g i+neighborField A b g i := by
      have h := sum_le_sum (s:=univ) (fun j _=>term i j)
      have id j : A i j*b j*(g i+g j)=A i j*b j*g i+neighborMass A b i j*g j := by unfold neighborMass;ring
      simp only [id,sum_add_distrib,←sum_mul] at h
      exact h
    let B := ∑ i,b i*g i
    have agg := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (localB i) (b0 i))
    have cap := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_right
      ((nonnegative_degree A tf b b0 i).2.trans heavy) (mul_nonneg (b0 i) (g0 i)))
    have eq1 i : b i*(d i*x)=b i*d i*x := by ring
    have eq2 i : b i*(d i*g i)=b i*d i*g i := by ring
    have eq3 i : d i*(b i*g i)=b i*d i*g i := by ring
    simp only [mul_add,eq1,eq2,sum_add_distrib,neighbor_expectation A tf.symmetry,←sum_mul] at agg
    change (∑ i,d i*(b i*g i))≤∑ i,x*(b i*g i) at cap
    simp only [eq3,←mul_sum] at cap
    change (∑ i,b i*d i)*x≤(∑ i,b i*d i*g i)+(∑ i,b i*d i*g i) at agg
    have paid : (∑ i,b i*d i)≤2*B := by
      apply le_of_mul_le_mul_right (a:=x) _ xp
      change (∑ i,b i*d i*g i)≤x*B at cap
      linarith only [agg,cap,mul_comm x B,show 2*B*x=2*(B*x) by ring]
    have line i : b i*g i=b i*x-b i*row A a i := by dsimp [g];ring
    have budget : B=y*x-form A b a := by simp only [B,line,sum_sub_distrib,←sum_mul,y,form]
    have cost : 2*energy A b=∑ i,b i*d i := by unfold energy R4Rounding.cost form;ring
    have split := R4Rounding.splitCost A tf.symmetry a b 1 1
    simp only [one_mul,one_pow,mul_one,ind,zero_add] at split
    rw [form_symm tf.symmetry a b] at split
    change energy A (fun i=>a i+b i)=_ at split
    nlinarith only [split,paid,budget,cost]
  · have x0 : x=0 := le_antisymm (le_of_not_gt xp) (sum_nonneg (fun i _=>a0 i))
    have yZ : y=0 := le_antisymm (heavy.trans_eq x0) y0
    have aZ i : a i=0 := le_antisymm ((single_le_sum (fun j _=>a0 j) (mem_univ i)).trans_eq x0) (a0 i)
    have bZ i : b i=0 := le_antisymm ((single_le_sum (fun j _=>b0 j) (mem_univ i)).trans_eq yZ) (b0 i)
    simp [aZ,bZ,energy,R4Rounding.cost,form]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.exterior_density
