import Main_ColoredExpectedCollection
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.IntegerLedger
open Cuts PentagonGluing

theorem finite_dot {n:Nat} (w:Weights) (shape:w.size=n) (col:Column):
    dot w col=∑ j:Fin n,atW w j*incidence j col:=by
  induction col with
  | nil=>simp [dot,incidence]
  | cons p tail ih=>
    rcases p with ⟨k,v⟩
    have split (j:Fin n):incidence j ((k,v)::tail)=(if k=j.val then v else 0)+incidence j tail:=rfl
    simp_rw [split,mul_add,sum_add_distrib,←ih]
    simp only [dot,List.map_cons,List.sum_cons,add_left_inj]
    by_cases h:k<n
    · let i:Fin n:=⟨k,h⟩
      have indicator (j:Fin n):atW w j*(if k=j.val then v else 0)=(if j=i then atW w j*v else 0):=by
        by_cases e:j=i
        · subst j;simp [i]
        · have ne:k≠j.val:=fun q=>e (Fin.ext q.symm)
          simp [e,ne]
      simp_rw [indicator];simp [i,atW]
    · have off:¬k<w.size:=shape.symm▸h
      have ne (j:Fin n):k≠j.val:=fun q=>h (q▸j.isLt)
      simp [ne,Array.getElem?_eq_none_iff.mpr (by omega: w.size≤k)]

theorem expected_dot {Ω:Type} [Fintype Ω] (π:V Ω) (col:Ω→Column) {n:Nat} (w:Weights) (shape:w.size=n) (u:Int):
    average π (fun k=>(dot w (col k):ℝ)/u)=
      ledgerValue (fun i:Fin n=>average π (fun k=>(incidence i (col k):ℝ))) u w:=by
  have point (k:Ω):(dot w (col k):ℝ)/u=
       ∑ j:Fin n,((atW w j:ℝ)/u)*(incidence j (col k):ℝ):=by
    rw [finite_dot w shape]
    push_cast
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [point,avg_sum,avg_scale]
  rfl
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.finite_dot
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.expected_dot
