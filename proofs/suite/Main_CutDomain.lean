import Main_CutMoments
import Main_Independence
import Main_Cuts
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open DegreeReduction Minimum PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def removeInside (E : I→I→Prop) (s : Finset I) (i j : I) := E i j ∧ ¬(i∈s ∧ j∈s)
instance {E : I→I→Prop} [DecidableRel E] (s : Finset I) : DecidableRel (removeInside E s) :=
  fun i j=>inferInstanceAs (Decidable (E i j ∧ ¬(i∈s ∧ j∈s)))

theorem restore_edges (E : I→I→Prop) [DecidableRel E] (s : Finset I) (f : V I) :
    energy (matrixOf E) f=energy (matrixOf (removeInside E s)) f+energy (matrixOf E) (shore f s) := by
  let A := matrixOf E
  let B := matrixOf (removeInside E s)
  have terms (i j : I) : f i*(A i j*f j)=f i*(B i j*f j)+shore f s i*(A i j*shore f s j) := by
    by_cases inI : i∈s <;> by_cases inJ : j∈s <;> simp [A,B,shore,matrixOf,removeInside,inI,inJ]
  have sum := sum_congr (s₁:=univ) rfl (fun i _=>sum_congr (s₁:=univ) rfl (fun j _=>terms i j))
  simp only [sum_add_distrib,←mul_sum] at sum
  change form A f f=form B f f+form A (shore f s) (shore f s) at sum
  unfold energy R4Rounding.cost;dsimp [A,B] at sum;linarith

theorem upper_completion (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) {w : V I} (hw : capacities w) (s : Finset I) (ind : Independent E s)
    {x : ℝ} (mass : value w s=x) (lo : 2/5≤x) (hi : x≤1/2) (input : CompletionBound) :
    beta (matrixOf E) w≤x*(1/2-x)/2 := by
  classical
  let allSets := univ.filter (Independent E)
  have member : s∈allSets := mem_filter.mpr ⟨mem_univ _,ind⟩
  obtain ⟨r,rr,top⟩ := exists_max_image allSets (value w) ⟨s,member⟩
  have stable := (mem_filter.mp rr).2
  have minX : x≤value w r := mass ▸ top s member
  by_cases big : 1/2≤value w r
  · exact (large_independent hw r stable big).trans (by have := mul_nonneg (by linarith : 0≤x)
                                                          (show 0≤1/2-x by linarith);linarith)
  · have cost := input I E sy ir tf w hw r stable
        (fun j hj=>top j (mem_filter.mpr ⟨mem_univ j,hj⟩)) (lo.trans minX) (le_of_not_ge big)
    have diff := mul_nonneg (sub_nonneg.mpr minX) (show 0≤x+value w r-1/2 by linarith)
    nlinarith only [diff,cost]

theorem physical_domain (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) {w : V I} (hw : capacities w) (s : Finset I) {x : ℝ}
    (mass : value w s=x) (smaller : x≤1/2) (cut : insideCost (matrixOf E) w s≤2/47)
    (input : CompletionBound) (bad : 49/2000≤beta (matrixOf E) w) : 1/3<x ∧ x<23/50 := by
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
  apply domain (j:=j) (by linarith)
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
    change 49/2000≤beta A w at bad
    linarith
  · exact proportional_shore A sym hw sᶜ y (by linarith) bad
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.restore_edges
#print axioms SparseHalfSuite.Cuts.upper_completion
#print axioms SparseHalfSuite.Cuts.physical_domain
