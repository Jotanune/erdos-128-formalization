import Main_VegaDegreeClip

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts
variable {J L I : Type} [Fintype J] [Fintype L]

def Represents (points : J → I → ℝ) (w : I → ℝ) : Prop :=
  ∃ θ : V J, capacities θ ∧ ∀ i, average θ (fun j => points j i) = w i

/-- Coalesce duplicated indices after a cut without changing mass or any coordinate. -/
theorem coalesce (q : L → I → ℝ) (w : I → ℝ) (a b : J → L) (u v : V J)
    (huv : ∀ j, 0 ≤ u j ∧ 0 ≤ v j) (mass : (∑ j, (u j+v j))=1)
    (hit : ∀ i, (∑ j, (u j*q (a j) i+v j*q (b j) i)) = w i) : Represents q w := by
  classical
  let push (z : J → L) (t : V J) (l : L) := ∑ j, if z j=l then t j else 0
  have act (z : J → L) (t : V J) (f : V L) :
      ∑ l, push z t l * f l = ∑ j, t j*f (z j) := by
    dsimp [push]
    simp_rw [sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have sumlaw (z : J → L) (t : V J) : (∑ l, push z t l) = ∑ j, t j := by
    simpa using act z t (fun _ => 1)
  have nonneg (z : J → L) (t : V J) (ht : ∀ j,0≤t j) (l:L) : 0≤push z t l :=
    sum_nonneg (fun j _ => by split <;> simp [ht])
  refine ⟨fun l => push a u l + push b v l, ⟨fun l =>
    add_nonneg (nonneg a u (fun j => (huv j).1) l) (nonneg b v (fun j => (huv j).2) l), ?_⟩, ?_⟩
  · simpa only [sum_add_distrib,sumlaw] using mass
  · intro i
    unfold average
    simp_rw [add_mul,sum_add_distrib,act,← sum_add_distrib]
    exact hit i

/-- The good rows may be repeated at a dummy index used for the discarded
row. The dummy has weight zero. This removes any condition on indexing order. -/
theorem clip_representations (p : J → I → ℝ) (q : L → I → ℝ) (w : I → ℝ) (g : I)
    (bad : J) (a b : J → L) (old : Represents p w) (admissible : 0 ≤ w g)
    (depth : p bad g < 0) (good : ∀ j, 0 ≤ q (a j) g)
    (kept : ∀ j, j≠bad → ∀ i, q (a j) i = p j i)
    (contacts : ∀ j i, (-p bad g)*q (a j) i + q (a j) g*p bad i =
      ((-p bad g)+q (a j) g)*q (b j) i) : Represents q w := by
  classical
  obtain ⟨θ,law,raw⟩ := old
  let keep j := if j=bad then 0 else θ j
  have split_sum (f h : J → ℝ) (agree : ∀ j, j≠bad → h j=f j) :
      θ bad*f bad + (∑ j, keep j*h j) = ∑ j, θ j*f j := by
    calc
      _ = (∑ j, if j=bad then θ bad*f bad else 0) + (∑ j, keep j*h j) := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases same : j=bad
        · simp [same,keep]
        · simp [same,keep,agree j same]
  have pos : 0 < -p bad g := neg_pos.mpr depth
  have mass : (∑ j, keep j)+θ bad=1 := by
    simpa [add_comm,law.2] using split_sum (fun _=>1) (fun _=>1) (by simp)
  have coords (i : I) : θ bad*p bad i + (∑ j, keep j*q (a j) i) = w i :=
    (split_sum (fun j => p j i) (fun j => q (a j) i) (fun j h => kept j h i)).trans (raw i)
  have feasible : θ bad*(-p bad g) ≤ ∑ j, keep j*q (a j) g := by
    linarith only [coords g,admissible]
  obtain ⟨u,v,nonneg,total,found⟩ := one_negative_clip (fun j => q (a j)) (p bad)
    (fun j => q (a j) g) keep pos (law.1 bad) good
    (fun j => by dsimp [keep]; split <;> simp [law.1]) mass feasible
  apply coalesce q w a b u v nonneg total
  intro i
  have correct j : ((-p bad g)*q (a j) i+q (a j) g*p bad i)/((-p bad g)+q (a j) g)=q (b j) i := by
    apply (div_eq_iff (add_pos_of_pos_of_nonneg pos (good j)).ne').mpr
    rw [contacts, mul_comm]
  simpa only [correct,coords] using (found i).symm

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.coalesce
#print axioms SparseHalfSuite.VegaDegree.clip_representations
