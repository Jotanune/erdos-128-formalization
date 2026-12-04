import Main_Independence
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open DegreeReduction
noncomputable section

def pairWeight {I : Type} (w : V I) (s : Finset I) := ∑ i∈s,∑ j∈s,w i*w j

theorem fixed_pair {I : Type} (w : V I) (s : Finset I) :
    pairWeight w s=(value w s)^2 := by simp only [pairWeight,value,←mul_sum,←sum_mul,pow_two]

def marginOne : ℝ := 30780955126153/75000000000003
def marginTwo : ℝ := 126340158328391/750000000000030
def pairGap : ℝ := 839889847257539029191083/56250000000004500000000000090

theorem observed_gap : marginTwo-marginOne^2=pairGap ∧ 0<pairGap := by
  norm_num [marginOne,marginTwo,pairGap]

theorem no_fixed_cut {I : Type} (w : V I) (s : Finset I) :
    ¬(value w s=marginOne ∧ pairWeight w s=marginTwo) := by
  rintro ⟨single,pair⟩
  have eq := fixed_pair w s
  rw [single,pair] at eq
  linarith only [observed_gap.1,observed_gap.2,eq]

theorem mixed_pair {I J : Type} [Fintype J] (p : V J) (law : capacities p)
    (w : J→V I) (s : J→Finset I) :
    let m := ∑ j,p j*value (w j) (s j)
    (∑ j,p j*pairWeight (w j) (s j))-m^2=∑ j,p j*(value (w j) (s j)-m)^2 := by
  let m := ∑ j,p j*value (w j) (s j)
  change _-m^2=∑ j,p j*(value (w j) (s j)-m)^2
  have expand j : p j*(value (w j) (s j)-m)^2=
      p j*(value (w j) (s j))^2-(2*m)*(p j*value (w j) (s j))+m^2*p j := by ring
  simp only [expand,fixed_pair,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one]
  change _-m^2=_-(2*m)*m+m^2
  ring
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.fixed_pair
#print axioms SparseHalfSuite.Cuts.observed_gap
#print axioms SparseHalfSuite.Cuts.no_fixed_cut
#print axioms SparseHalfSuite.Cuts.mixed_pair
