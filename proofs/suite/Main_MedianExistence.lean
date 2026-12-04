import Main_Median
open Finset R3Spectral
namespace SparseHalfSuite.FormalMedian
noncomputable section
variable {I : Type} [Fintype I]

theorem exists_median (D : V I) {w : V I} (hw : capacities w) : ∃ m,MedianAt D w m := by
  classical
  have someSite : Nonempty I := by
    by_contra! no
    letI : IsEmpty I := ⟨fun i=>no ⟨i⟩⟩
    have total := hw.2
    simp at total
  let values := univ.image D
  have memD i : D i∈values := mem_image_of_mem _ (mem_univ i)
  have nonempty : values.Nonempty := ⟨_,memD (Classical.choice someSite)⟩
  let C (c : ℝ) := ∑ i,if D i≤c then w i else 0
  let top := values.max' nonempty
  have bound i : D i≤top := Finset.le_max' values _ (memD i)
  have full : C top=1 := by simp [C,bound,hw.2]
  let good := values.filter (fun m=>1/2≤C m)
  have g : good.Nonempty := ⟨top,mem_filter.mpr ⟨max'_mem _ _,by linarith⟩⟩
  let m := good.min' g
  have gm : m∈good := min'_mem _ _
  have cm : 1/2≤C m := (mem_filter.mp gm).2
  refine ⟨m,?_,?_⟩
  · let below := values.filter (·<m)
    by_cases empty : below.Nonempty
    · let b := below.max' empty
      have inside : b∈below := max'_mem _ _
      have bm : b<m := (mem_filter.mp inside).2
      have notgood : ¬1/2≤C b := by
        intro h
        have bg : b∈good := mem_filter.mpr ⟨(mem_filter.mp inside).1,h⟩
        exact (not_le_of_gt bm) (Finset.min'_le good b bg)
      have pred i : D i<m ↔ D i≤b :=
        ⟨fun h=>Finset.le_max' below _ (mem_filter.mpr ⟨memD i,h⟩),fun h=>h.trans_lt bm⟩
      change (∑ i,if D i<m then w i else 0)≤1/2
      simpa only [C,pred] using (le_of_not_ge notgood : C b≤1/2)
    · have none i : ¬D i<m := fun h=>empty ⟨_,mem_filter.mpr ⟨memD i,h⟩⟩
      simp [none]
  · have split i : (if m<D i then w i else 0)+(if D i≤m then w i else 0)=w i := by
      by_cases h : D i≤m <;> simp [h,lt_of_not_ge,not_lt_of_ge]
    have total := Finset.sum_congr (s₁:=univ) rfl (fun i _=>split i)
    simp only [sum_add_distrib,hw.2] at total
    dsimp [C] at cm;linarith
end
end SparseHalfSuite.FormalMedian
#print axioms SparseHalfSuite.FormalMedian.exists_median
