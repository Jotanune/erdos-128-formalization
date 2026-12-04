import Main_ColoredProjectionLaw
import Main_ColoredMarkedThreshold
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def levelMark (A : M I) (w : V I) (S : Finset I) (q : ℝ):Finset I :=
  Sᶜ.filter fun i=>q*value w S<row A (shore w S) i
def levelField (E : I→I→Prop) [DecidableRel E] (S : Finset I) (q : ℝ) (i j : I):ℝ:=
  if j∈S then bit (decide (E i j))-q else 0
theorem level_field_mean (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (q : ℝ) (i : I) :
    average w (levelField E S q i)=row (matrixOf E) (shore w S) i-q*value w S := by
  have term j : w j*levelField E S q i j=matrixOf E i j*shore w S j-q*shore w S j:=by
    by_cases h : j∈S <;> by_cases e : E i j <;> simp [h,e,levelField,shore,matrixOf,bit] <;> ring
  change (∑ j,w j*levelField E S q i j)=_
  simp_rw [term,sum_sub_distrib,←mul_sum]
  have mass : (∑ j,shore w S j)=value w S:=by simp [value,shore]
  rw [mass];rfl

def coreSignDraw {n : ℕ} [NeZero n] (E : I→I→Prop) [DecidableRel E] (S H partner : Finset I)
    (marked ed : Bool) (q : ℝ) (i j k : Fin n) (u : Fin n→I) :=
  let anchor : ℝ:=if u i∈(if marked then H else Sᶜ\H) ∧ u k∈partner ∧ decide (E (u i) (u k))=ed then 1 else 0
  anchor * (signedPrice marked*levelField E S q (u i) (u j))

theorem core_threshold_rows (E : I→I→Prop) [DecidableRel E] (S partner : Finset I)
    (w : V I) (hw : capacities w) (q : ℝ) (marked ed : Bool) :
    let H:=levelMark (matrixOf E) w S q
    0≤average (sample w 5) (coreSignDraw E S H partner marked ed q 0 1 2) := by
  intro H
  let cohort:=if marked then H else Sᶜ\H
  let a i j : ℝ:=if i∈cohort ∧ j∈partner ∧ decide (E i j)=ed then 1 else 0
  let b i j:=signedPrice marked*levelField E S q i j
  let F (u : Fin 6→I):=a (u 0) (u 3)*b (u 0) (u 1)*(1:ℝ)
  have pay : 0≤average (sample w 6) F:=by
    apply integrated_root_factors w hw a b (fun _ _=>1)
    · intro i j;by_cases cond : i∈cohort ∧ j∈partner ∧ decide (E i j)=ed <;> simp [a,cond]
    · intro i live;obtain ⟨j,h⟩:=live
      have inc : i∈cohort:=by by_contra no;simp [a,no] at h
      constructor
      · change 0≤average w (fun p=>signedPrice marked*levelField E S q i p)
        rw [avg_scale,level_field_mean]
        cases marked with
        | true =>
          change i∈H at inc
          exact (by simpa [signedPrice] using sub_nonneg.mpr (le_of_lt (mem_filter.mp inc).2))
        | false =>
          change i∈Sᶜ\H at inc
          have low : row (matrixOf E) (shore w S) i≤q*value w S:=by
            apply le_of_not_gt;intro hi
            exact (mem_sdiff.mp inc).2 (mem_filter.mpr ⟨(mem_sdiff.mp inc).1,hi⟩)
          change 0≤(-1:ℝ)*_;linarith only [low]
      · rw [avg_constant w hw];norm_num
  let s:=Equiv.swap (2:Fin 6) 3
  have eq (z : Fin 6→I) : F (z ∘ s)=coreSignDraw E S H partner marked ed q 0 1 2 (dropSite z):=by
    change a (z 0) (z 2)*b (z 0) (z 1)*1=a (z 0) (z 2)*b (z 0) (z 1);ring
  have law:=expectation_permutation w s F
  simp_rw [eq] at law
  rw [drop_last_draw w hw] at law
  exact law.symm ▸ pay
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.level_field_mean
#print axioms SparseHalfSuite.ColoredCuts.core_threshold_rows
