import Main_CutDomain
import Main_RealCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open DegreeReduction Minimum PathStructure
noncomputable section

theorem displaced_threshold : (4899:ℝ)/200000<49/2000-2^(-(7000000:ℤ)) := by
  have height : (2:ℝ)^18≤2^(7000000:ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
  have tail := one_div_le_one_div_of_le (by norm_num : 0<(2:ℝ)^18) height
  rw [zpow_neg,←one_div];change _<49/2000-1/(2:ℝ)^(7000000:ℕ)
  exact lt_of_lt_of_le (b:=49/2000-1/(2:ℝ)^18) (by norm_num) (sub_le_sub_left tail _)

theorem shifted_scalar_domain {x j : ℝ} (cap : j≤2/47)
    (completion : 23/50≤x → j≤2/47+x*(1/2-x)/2-4899/200000)
    (buy : 4*(4899/200000)*(1-x)^2≤j) : 1/3<x ∧ x<23/50 := by
  constructor
  · by_contra! h
    nlinarith only [cap,buy,h,sq_nonneg (x-1/3)]
  · by_contra! h
    have q := completion h
    nlinarith only [q,buy,h,sq_nonneg (x-23/50)]

variable {I : Type} [Fintype I] [DecidableEq I]
theorem shifted_outer_domain (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) {w : V I} (hw : capacities w) (s : Finset I) {x : ℝ}
    (mass : value w s=x) (smaller : x≤1/2) (cut : insideCost (matrixOf E) w s≤2/47)
    (external : DiscreteCompletion) {T : ℝ} (threshold : 4899/200000≤T) (violator : T≤beta (matrixOf E) w) : 1/3<x ∧ x<23/50 := by
  have input := real_completion external
  have bad := threshold.trans violator
  let A := matrixOf E
  have nn i j : 0≤A i j := by unfold A matrixOf;split <;> norm_num
  have sym : symm A := by
    intro i j;by_cases e : E i j
    · simp [A,matrixOf,e,sy e]
    · simp [A,matrixOf,e,show ¬E j i from fun h=>e (sy h)]
  have y : (∑ i,shore w sᶜ i)=1-x := by
    have ms : (∑ i,shore w s i)=x := by simpa [shore,sum_ite_mem,value] using mass
    have all := sum_congr (s₁:=univ) rfl (fun i _=>congrFun (shore_decomposition w s) i)
    simp only [sum_add_distrib,ms,hw.2] at all;linarith
  let j := energy A (shore w sᶜ)
  have ex : 0≤energy A (shore w s) := by
    unfold energy R4Rounding.cost form row
    exact div_nonneg (sum_nonneg (fun i _=>mul_nonneg (shore_nonneg hw _ i)
      (sum_nonneg (fun l _=>mul_nonneg (nn i l) (shore_nonneg hw _ l))))) (by norm_num)
  change energy A (shore w s)+j≤2/47 at cut
  apply shifted_scalar_domain (j:=j) (by linarith)
  · intro step
    let B := removeInside E s
    letI : DecidableRel B := fun i j=>inferInstanceAs (Decidable (removeInside E s i j))
    have bs : Symmetric B := fun _ _ h=>⟨sy h.1,fun p=>h.2 ⟨p.2,p.1⟩⟩
    have bt : TriangleFree B := fun i k l a b c=>tf i k l a.1 b.1 c.1
    have paid := upper_completion B bs (fun i h=>ir i h.1) bt hw s
      (fun i hi l hl edge=>edge.2 ⟨hi,hl⟩) mass (by linarith) smaller input
    obtain ⟨f,hf,optimal,_⟩ := optimum (matrixOf B) hw
    have monotone := energy_mono (A:=A) nn (f:=shore f s)
      (fun i=>by by_cases mem : i∈s <;> simp [shore,mem,(hf.1 i).1])
      (g:=shore w s) (fun i=>by by_cases mem : i∈s <;> simp [shore,mem,(hf.1 i).2])
    have restore := restore_edges E s f
    have allowed := beta_le (A:=A) hw hf
    change energy A f=energy (matrixOf B) f+energy A (shore f s) at restore
    change 4899/200000≤beta A w at bad
    linarith
  · exact proportional_shore A sym hw sᶜ y (by linarith) bad
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.displaced_threshold
#print axioms SparseHalfSuite.Cuts.shifted_scalar_domain
#print axioms SparseHalfSuite.Cuts.shifted_outer_domain
