import Colours.Group

/-! Maximize after summing all terms with the same initial position, also over deletions of the unused sixth position. Coincident sites may be maximized separately. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}


open L128.Host

variable {L C : List ℕ}
def total (f : Fin 6 → ℤ) := f 0+f 1+f 2+f 3+f 4+f 5

def testView (L C : List ℕ) (q : Bill) (v : View) : ℤ :=
  total fun j=>(group L C q v j).top

theorem total_sum (f : Fin 6 → ℤ) : total f = ∑ i,f i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  unfold total
  simp only [add_assoc]
  rfl

theorem collect_exact (hl : complete 6 L=true) (hc : complete 3 C=true)
    (q : Bill) (v : View) (t : Fin 6 → ℝ) :
    (∑ j,(group L C q v j).pay (t j))=tally q v t := by
  simp only [group_pay hl hc]
  rw [sum_comm]
  simp [tally]

theorem testView_sound (hl : complete 6 L=true) (hc : complete 3 C=true)
    (q : Bill) (v : View) (h : testView L C q v < 0) : Defeats q v := by
  intro t ht
  rw [← collect_exact hl hc]
  have h' : (∑ j,(group L C q v j).top) < 0 := (total_sum _) ▸ h
  have H : (∑ j,((group L C q v j).top:ℝ)) < 0 := by exact_mod_cast h'
  exact lt_of_le_of_lt (sum_le_sum fun i _=>Due.pay_le _ (ht i)) H

end
end L128.Colours
#print axioms L128.Colours.collect_exact
#print axioms L128.Colours.testView_sound
