import ThirdVegaBase
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}


def X (n : ℕ) : Site n := .inr (.inr (.inr 0))
def Y (n : ℕ) : Site n := .inr (.inr (.inr 1))
def root (n : ℕ) : Site n := .inl (red 0)
def pole (n : ℕ) (i : Fin 3) : Site n:=.inr (.inl i)
def antipole (n : ℕ) (i : Fin 3) : Site n:=.inr (.inr (.inl i))

def core (w : V (Site n)) : V (Core n) := fun i=>w (.inl i)
def left (w : V (Site n)) : V (Fin 3) := fun i=>w (pole n i)
def right (w : V (Site n)) : V (Fin 3) := fun i=>w (antipole n i)
def border (w : V (Site n)) := zonal zone (core w)
def centre (w : V (Site n)) := w (X n)+w (Y n)
def price (w : V (Site n)) := Border.slack zone (core w) (left w) (right w) (w (X n)) (w (Y n))

structure Weighted (w : V (Site n)) : Prop where
  law : capacities w
  active : ∀ i, i≠root n → i≠Y n → 0<w i
  low : ∀ i,0<w i → 1/3≤row (graph n) w i

theorem reconstruct (w : V (Site n)) :
    profile (core w) (left w) (right w) (w (X n)) (w (Y n))=w := by
  funext i
  rcases i with i|i|i|i
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

namespace Weighted
variable {w : V (Site n)} (h : Weighted w)
include h
theorem red_pos (i : Fin (n+2)) (hi : 0< i.val) : 0<core w (red i) :=
  h.active _ (by simp [root,red,show i≠0 from (show (0:Fin (n+2))< i from hi).ne']) (by simp [red,Y])
theorem blue_pos (i : Fin (n+2)) : 0<core w (blue i) :=
  h.active _ (by simp [root,red,blue]) (by simp [blue,Y])
theorem green_pos (i : Fin (n+1)) : 0<core w (green i) :=
  h.active _ (by simp [root,red,green]) (by simp [green,Y])

theorem linked (j k : Fin 3) (off : j≠k) :
    ∃ i l : Core n,zone i=j ∧ zone l=k ∧ 0<core w i ∧ 0<core w l ∧ 0<base n i l := by
  let r : Fin (n+2):=⟨1,by omega⟩
  let g : Fin (n+1):=0
  have a : 0<base n (red r) (blue r) := by rw [rb];simp
  have b : 0<base n (blue 0) (green g) := by rw [bg];simp [g]
  have c : 0<base n (green g) (red r) := by rw [gr];simp [g,r]
  have rp:=h.red_pos r (by simp [r])
  have bp:=h.blue_pos r
  have gp:=h.green_pos g
  fin_cases j <;> fin_cases k <;> try exact False.elim (off rfl)
  · exact ⟨red r,blue r,rfl,rfl,rp,bp,a⟩
  · exact ⟨red r,green g,rfl,rfl,rp,gp,by rw [symmetry n];exact c⟩
  · exact ⟨blue r,red r,rfl,rfl,bp,rp,by rw [symmetry n];exact a⟩
  · exact ⟨blue 0,green g,rfl,rfl,h.blue_pos _,gp,b⟩
  · exact ⟨green g,red r,rfl,rfl,gp,rp,c⟩
  · exact ⟨green g,blue 0,rfl,rfl,gp,h.blue_pos _,by rw [symmetry n];exact b⟩

theorem setup : Setup (base n) zone (core w) (left w) (right w) (w (X n)) (w (Y n)) := by
  refine ⟨by rw [reconstruct];exact h.law,symmetry n,entries n,pure,noTri,h.linked,?_,?_,?_,?_⟩
  · intro i
    exact h.active (pole n i) (by simp [pole,root]) (by simp [pole,Y])
  · intro i
    exact h.active (antipole n i) (by simp [antipole,root]) (by simp [antipole,Y])
  · exact h.active _ (by simp [X,root]) (by simp [X,Y])
  · rw [reconstruct]
    exact h.low

theorem tiny (bmrs : OrdinaryAndrasfai) (small : ∀ i,border w i≤5/48) :
    beta (graph n) w<1/50 := by
  have hand:=normalized_core_hand (base n) (core w) h.setup.unc
    (published_core_transfer (base n) (symmetry n) (entries n) (base_ordinary n bmrs))
  have ok:=h.setup.tiny hand small
  rw [reconstruct] at ok
  exact ok

theorem small (bmrs : OrdinaryAndrasfai) (small : centre w≤1/18) :
    beta (graph n) w<1/50 := by
  have ok:=h.setup.published_small_centres (base_ordinary n bmrs) small
  rw [reconstruct] at ok
  exact ok

theorem finish {t j k : Fin 3} (c : Choice t j k)
    (test : Test (border w t) (price w j+price w k)
       (left w j) (left w k) (right w j) (right w k)) :
    beta (graph n) w<1/50 := by
  have ok:=h.setup.extend c test
  rw [reconstruct] at ok
  exact ok

theorem price_nonneg (i) : 0≤price w i:=h.setup.sl i
theorem price_total : price w 0+price w 1+price w 2=centre w := by
  simpa only [Fin.sum_univ_three] using h.setup.slack_sum

theorem border_total : border w 0+border w 1+border w 2≤1/3+centre w := by
  have m:=zone_mass zone (core w)
  rw [Fin.sum_univ_three] at m
  have t:=h.setup.size
  rw [←m] at t
  exact (le_of_eq_of_le (by unfold border;ring) t).trans_eq (by unfold centre;ring)

theorem both (pos : 0<w (Y n)) : border w 0+border w 1+border w 2≤1/3 := by
  have m:=zone_mass zone (core w)
  rw [Fin.sum_univ_three] at m
  unfold border
  rw [m]
  linarith only [h.setup.centre,h.setup.other pos,h.setup.total]
end Weighted

end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.reconstruct
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.linked
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.setup
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.tiny
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.small
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.finish
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.price_nonneg
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.price_total
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.border_total
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.both
