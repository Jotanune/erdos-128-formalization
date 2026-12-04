import Main_FractionalCut
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def toggleCut (S U : Finset I) := univ.filter (fun i=>xor (decide (i∈S)) (decide (i∈U)))
def insideFlag (S : Finset I) (i j : I) := (decide (i∈S))==(decide (j∈S))
def boundaryGain (A : M I) (w : V I) (S U : Finset I) :=
  (∑ i,∑ j,(A i j*w i*w j)*(if insideFlag U i j then (0:ℝ) else if insideFlag S i j then 1 else -1))/2

theorem toggle_inverse (S T : Finset I) : toggleCut S (toggleCut S T)=T := by
  ext i;by_cases a : i∈S <;> by_cases b : i∈T <;> simp [toggleCut,a,b]

theorem internal_edge_sum (A : M I) (w : V I) (S : Finset I) :
    insideCost A w S=(∑ i,∑ j,(if insideFlag S i j then A i j*w i*w j else 0))/2 := by
  have formula (f : V I) : energy A f=(∑ i,∑ j,f i*(A i j*f j))/2 := by simp only [energy,R4Rounding.cost,form,row,mul_sum]
  unfold insideCost;rw [formula,formula,←add_div,←sum_add_distrib]
  congr 1;apply sum_congr rfl;intro i _
  rw [←sum_add_distrib];apply sum_congr rfl;intro j _
  by_cases a : i∈S <;> by_cases b : j∈S <;> simp [shore,insideFlag,a,b] <;> ring

theorem exact_cut_gain (A : M I) (w : V I) (S U : Finset I) :
    insideCost A w S-insideCost A w (toggleCut S U)=boundaryGain A w S U := by
  rw [internal_edge_sum,internal_edge_sum,←sub_div,←sum_sub_distrib];unfold boundaryGain
  congr 1;apply sum_congr rfl;intro i _
  rw [←sum_sub_distrib];apply sum_congr rfl;intro j _
  by_cases a : i∈S <;> by_cases b : j∈S <;> by_cases c : i∈U <;> by_cases d : j∈U <;> simp [toggleCut,insideFlag,a,b,c,d]

theorem minimum_iff_boundary (A : M I) (w : V I) (S : Finset I) :
    (∀ T,insideCost A w S ≤ insideCost A w T) ↔ ∀ U,boundaryGain A w S U≤0 := by
  constructor
  · intro best U;rw [←exact_cut_gain];exact sub_nonpos.mpr (best _)
  · intro cuts T;have h:=cuts (toggleCut S T)
    rw [←exact_cut_gain,toggle_inverse] at h;exact sub_nonpos.mp h
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.toggle_inverse
#print axioms SparseHalfSuite.Cuts.internal_edge_sum
#print axioms SparseHalfSuite.Cuts.exact_cut_gain
#print axioms SparseHalfSuite.Cuts.minimum_iff_boundary
