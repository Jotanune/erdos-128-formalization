import ThirdHexEnd
import ThirdVegaBase
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

open scoped Classical
def earlier (c : I→Fin 3) (p : I→ℝ) (i j : I) := p j<p i ∨ p j=p i ∧ c i<c j
def above (c : I→Fin 3) (p : I→ℝ) (i : I) := univ.filter (fun j=>earlier c p j i)
def rank (c : I→Fin 3) (p : I→ℝ) (i : I) := (above c p i).card

variable {c : I→Fin 3} {p : I→ℝ} {a b d : I}

omit [Fintype I] in
theorem earlier_trans (u : earlier c p a b) (v : earlier c p b d) : earlier c p a d := by
  rcases u with h|⟨h,r⟩ <;> rcases v with g|⟨g,s⟩
  · exact Or.inl (g.trans h)
  · exact Or.inl (g.trans_lt h)
  · exact Or.inl (g.trans_eq h)
  · exact Or.inr ⟨g.trans h,r.trans s⟩

theorem rank_lt (edge : earlier c p a b) : rank c p a < rank c p b := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,earlier_trans (mem_filter.mp hj).2 edge⟩
  · intro back
    have self:=(mem_filter.mp (back (mem_filter.mpr ⟨mem_univ a,edge⟩))).2
    simp [earlier] at self

theorem rank_le (c : I→Fin 3) (p : I→ℝ) (i : I) : rank c p i<Fintype.card I := by
  rw [← card_univ]
  apply card_lt_card
  refine ⟨subset_univ _,?_⟩
  intro bad
  have h:=(mem_filter.mp (bad (mem_univ i))).2
  simp [earlier] at h

def imageSite (c : I→Fin 3) (p : I→ℝ) (i : I) : Fin (3*(Fintype.card I+1)-1) :=
  ⟨(c i).val*(Fintype.card I+1)+rank c p i,by
    have b:=rank_le c p i
    have z : (c i).val ≤ 2:=by omega
    have a:=Nat.mul_le_mul_right (Fintype.card I+1) z
    omega⟩

theorem oriented (step : c b=c a+1) (edge : earlier c p a b) :
    Crown.cyclic (Fintype.card I+1) (imageSite c p a).val (imageSite c p b).val = true := by
  have r:=rank_lt edge
  have hi:=rank_le c p b
  simp only [Crown.cyclic,imageSite,decide_eq_true_eq,step]
  generalize c a = i
  have cases' : ∀ i:Fin 3, (i.val=0 ∧ (i+1).val=1) ∨ (i.val=1 ∧ (i+1).val=2) ∨
      (i.val=2 ∧ (i+1).val=0) := by decide
  rcases cases' i with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> omega

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.earlier_trans
#print axioms SparseHalfSuite.Graphon.Third.Six.rank_lt
#print axioms SparseHalfSuite.Graphon.Third.Six.rank_le
#print axioms SparseHalfSuite.Graphon.Third.Six.oriented
