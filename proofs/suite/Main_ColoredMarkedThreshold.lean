import Main_ColoredMarkedLaw
import Main_ColoredRootFields
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section

def markedAnchor (marked partner ed : Bool) (a : MarkedSix) : ℝ :=
  if a.1.1 0=false ∧ a.2 0=marked ∧ a.1.1 2=partner ∧ a.1.2 0 2=ed then 1 else 0
def signedPrice (marked : Bool) : ℝ := if marked then 1 else -1
def thresholdRow (marked partner ed : Bool) (a : MarkedSix) : ℝ :=
  markedAnchor marked partner ed a*(signedPrice marked*(if a.1.1 1 then bit (a.1.2 0 1)-1/2 else 0))

variable {I : Type} [Fintype I] [DecidableEq I]
theorem threshold_mean (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (i : I) :
    average w (fun j=>if j∈S then bit (decide (E i j))-1/2 else 0)=row (matrixOf E) (shore w S) i-value w S/2 := by
  let A:=matrixOf E
  have term j : w j*(if j∈S then bit (decide (E i j))-1/2 else 0)=A i j*shore w S j-(1/2)*shore w S j:=by
    by_cases h : j∈S <;> by_cases e : E i j <;> simp [h,e,A,shore,matrixOf,bit] <;> ring
  change (∑ j,w j*(if j∈S then bit (decide (E i j))-1/2 else 0))=_
  simp_rw [term,sum_sub_distrib,←mul_sum]
  have mass : (∑ j,shore w S j)=value w S:=by simp [value,shore]
  rw [mass];change row A (shore w S) i-1/2*value w S=row A (shore w S) i-value w S/2;ring

theorem physical_threshold (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (marked partner ed : Bool) :
    let U:=majorityMark (matrixOf E) w S
    0≤average (sample w 6) (fun u=>thresholdRow marked partner ed (markObservation E S U u)) := by
  intro U
  let a (i j : I):ℝ:=if i∉S ∧ decide (i∈U)=marked ∧ decide (j∈S)=partner ∧ decide (E i j)=ed then 1 else 0
  let b (i j : I):=signedPrice marked*(if j∈S then bit (decide (E i j))-1/2 else 0)
  let F (u : Fin 6→I):=a (u 0) (u 3)*b (u 0) (u 1)*(1:ℝ)
  have nonneg : 0≤average (sample w 6) F := by
    apply integrated_root_factors w hw a b (fun _ _=>1)
    · intro i j;dsimp only [a];split <;> norm_num
    · intro i live
      obtain ⟨j,h⟩:=live
      have ok : i∉S ∧ decide (i∈U)=marked ∧ decide (j∈S)=partner ∧ decide (E i j)=ed:=by
        by_contra no;simp [a,no] at h
      constructor
      · change 0≤average w (fun j=>signedPrice marked*(if j∈S then bit (decide (E i j))-1/2 else 0))
        rw [avg_scale,threshold_mean]
        cases marked with
        | true =>
          have p := (mem_filter.mp (of_decide_eq_true ok.2.1 : i∈U)).2
          simp only [signedPrice,if_true,one_mul];exact sub_nonneg.mpr (le_of_lt p)
        | false =>
          have h : ¬value w S/2<row (matrixOf E) (shore w S) i:=by
            intro price;exact of_decide_eq_false ok.2.1 (mem_filter.mpr ⟨mem_compl.mpr ok.1,price⟩)
          change 0≤(-1:ℝ)*(row (matrixOf E) (shore w S) i-value w S/2);linarith only [le_of_not_gt h]
      · rw [avg_constant w hw];norm_num
  let s:=Equiv.swap (2 : Fin 6) 3
  have pt (u : Fin 6→I) : F (u ∘ s)=thresholdRow marked partner ed (markObservation E S U u) := by
    change a (u 0) (u 2)*b (u 0) (u 1)*1=_
    simp [F,thresholdRow,markedAnchor,markObservation,observation,a,b]
  simp_rw [←pt,expectation_permutation];exact nonneg

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.threshold_mean
#print axioms SparseHalfSuite.ColoredCuts.physical_threshold
