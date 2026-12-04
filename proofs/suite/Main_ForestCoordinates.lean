import Main_ShiftedOuter
import Main_CompletionEnvelope
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open DegreeReduction Minimum PathStructure Completion
noncomputable section

def cutEnvelope (a : ℝ) := if a≤3/8 then lowerEnvelope a else a*(1/2-a)/2

theorem envelope_decreasing {x a : ℝ} (low : 1/3≤x) (order : x≤a) :
    cutEnvelope a≤cutEnvelope x := by
  by_cases small : a≤3/8
  · have sx := order.trans small
    simp only [cutEnvelope,if_pos small,if_pos sx,lowerEnvelope]
    nlinarith only [mul_nonneg (sub_nonneg.mpr order) (show 0≤5/4-3/2*(a+x) by linarith)]
  · rw [cutEnvelope,if_neg small]
    by_cases sx : x≤3/8
    · rw [cutEnvelope,if_pos sx,lowerEnvelope]
      have upper := mul_nonneg (show 0≤a-3/8 by linarith) (show 0≤a-1/8 by linarith)
      have lower := mul_nonneg (show 0≤3/8-x by linarith) (show 0≤5/4-3/2*(3/8+x) by linarith)
      nlinarith only [upper,lower]
    · rw [cutEnvelope,if_neg sx]
      nlinarith only [mul_nonneg (sub_nonneg.mpr order) (show 0≤x+a-1/2 by linarith)]

variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem independence_envelope (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (published : DiscreteCompletion) (s : Finset I) (ind : Independent E s)
    {x : ℝ} (mass : value w s=x) (lo : 1/3≤x) (hi : x≤1/2) : beta (matrixOf E) w≤cutEnvelope x := by
  classical
  let F := univ.filter (Independent E)
  have mem : s∈F := mem_filter.mpr ⟨mem_univ _,ind⟩
  obtain ⟨A,hA,great⟩ := exists_max_image F (value w) ⟨s,mem⟩
  let a := value w A
  have maxA (t) (ht : Independent E t) := great t (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have xa : x≤a := mass ▸ great s mem
  have stable := (mem_filter.mp hA).2
  by_cases big : 1/2≤a
  · have non := envelope_decreasing lo hi (a:=1/2)
    exact (large_independent hw A stable big).trans (by norm_num [cutEnvelope] at non;exact non)
  apply le_trans _ (envelope_decreasing lo xa)
  by_cases small : a≤3/8
  · rw [cutEnvelope,if_pos small]
    exact lower_completion sy ir tf hw A stable maxA (lo.trans xa) small
  · rw [cutEnvelope,if_neg small]
    exact completion_interior published E sy ir tf hw A stable (lt_of_not_ge small) (le_of_not_ge big)

theorem shore_envelope (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (published : DiscreteCompletion) (s : Finset I)
    {x : ℝ} (mass : value w s=x) (lo : 1/3≤x) (hi : x≤1/2) :
    beta (matrixOf E) w≤energy (matrixOf E) (shore w s)+cutEnvelope x := by
  let F := removeInside E s
  letI : DecidableRel F := fun _ _=>inferInstanceAs (Decidable (removeInside E s _ _))
  have sym : Symmetric F := fun _ _ h=>⟨sy h.1,fun p=>h.2 ⟨p.2,p.1⟩⟩
  have no : Irreflexive F := fun i h=>ir i h.1
  have triangle : TriangleFree F := fun i j k a b c=>tf i j k a.1 b.1 c.1
  have paid := independence_envelope sym no triangle hw published s (fun i a j b edge=>edge.2 ⟨a,b⟩) mass lo hi
  obtain ⟨f,hf,optimal,_⟩ := optimum (matrixOf F) hw
  have nn i j : 0≤matrixOf E i j := by unfold matrixOf;split <;> norm_num
  have mono := energy_mono (A:=matrixOf E) nn (f:=shore f s)
    (fun i=>by by_cases mem : i∈s <;> simp [shore,mem,(hf.1 i).1])
    (g:=shore w s) (fun i=>by by_cases mem : i∈s <;> simp [shore,mem,(hf.1 i).2])
  have restore := restore_edges E s f
  change energy (matrixOf E) f=energy (matrixOf F) f+energy (matrixOf E) (shore f s) at restore
  linarith only [beta_le (A:=matrixOf E) hw hf,paid,optimal,restore,mono]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.envelope_decreasing
#print axioms SparseHalfSuite.Cuts.independence_envelope
#print axioms SparseHalfSuite.Cuts.shore_envelope
