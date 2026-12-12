import ThirdVegaOmissions
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}


def edgeSum (n : ℕ) (h : Fin (n+1)) (b : Fin (n+2)) (i : Core n) :=
  base n (red h.succ) i + base n (blue b) i + base n (green h) i

theorem count_red (h : Fin (n+1)) (v : Core n) :
    edgeSum n h h.succ v = 1+if v=red h.succ then 1 else 0 := by
  have val₁ : h.succ.val=h.val+1 := rfl
  have val₂ : h.castSucc.val=h.val := rfl
  unfold edgeSum
  rcases v with v|v|v
  · change base n (red h.succ) (red v)+base n (blue h.succ) (red v)+base n (green h) (red v)=
      1+if red v=red h.succ then 1 else 0
    rw [pure (red h.succ) (red v) rfl,symmetry n (blue h.succ) (red v),rb,gr]
    simp only [red,Sum.inl.injEq,Fin.val_succ]
    split_ifs <;> first | norm_num1;done | omega
  · change base n (red h.succ) (blue v)+base n (blue h.succ) (blue v)+base n (green h) (blue v)=
      1+if blue v=red h.succ then 1 else 0
    rw [rb,pure (blue h.succ) (blue v) rfl,symmetry n (green h) (blue v),bg]
    simp only [blue,red,reduceCtorEq,if_false]
    split_ifs <;> first | norm_num1;done | omega
  · change base n (red h.succ) (green v)+base n (blue h.succ) (green v)+base n (green h) (green v)=
      1+if green v=red h.succ then 1 else 0
    rw [symmetry n (red h.succ) (green v),gr,bg,pure (green h) (green v) rfl]
    simp only [green,red,reduceCtorEq,if_false]
    split_ifs <;> first | norm_num1;done | omega

theorem count_green (h : Fin (n+1)) (v : Core n) :
    edgeSum n h h.castSucc v = 1+if v=green h then 1 else 0 := by
  have val₁ : h.succ.val=h.val+1 := rfl
  have val₂ : h.castSucc.val=h.val := rfl
  unfold edgeSum
  rcases v with v|v|v
  · change base n (red h.succ) (red v)+base n (blue h.castSucc) (red v)+base n (green h) (red v)=
      1+if red v=green h then 1 else 0
    rw [pure (red h.succ) (red v) rfl,symmetry n (blue h.castSucc) (red v),rb,gr]
    simp only [red,green,reduceCtorEq,if_false]
    split_ifs <;> first | norm_num1;done | omega
  · change base n (red h.succ) (blue v)+base n (blue h.castSucc) (blue v)+base n (green h) (blue v)=
      1+if blue v=green h then 1 else 0
    rw [rb,pure (blue h.castSucc) (blue v) rfl,symmetry n (green h) (blue v),bg]
    simp only [blue,green,Sum.inr.injEq,reduceCtorEq,if_false]
    split_ifs <;> first | norm_num1;done | omega
  · change base n (red h.succ) (green v)+base n (blue h.castSucc) (green v)+base n (green h) (green v)=
      1+if green v=green h then 1 else 0
    rw [symmetry n (red h.succ) (green v),gr,bg,pure (green h) (green v) rfl]
    simp only [green,Sum.inr.injEq,Fin.val_succ,Fin.coe_castSucc]
    split_ifs <;> first | norm_num1;done | omega

end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.count_red
#print axioms SparseHalfSuite.Graphon.Third.Crown.count_green
