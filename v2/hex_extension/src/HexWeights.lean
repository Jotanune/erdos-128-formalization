import HexMapping
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

variable [DecidableEq I]
def picked (b : Bool) (a : Fin 2) : Fin 3 := if b==decide (a=1) then 1 else 2
theorem label_centre : ∀ b a k j m,seat b (label k j) m=some (axis a) ↔
    j=core (k+picked b a) ∧ m=false := by decide +kernel

omit [Fintype I] [DecidableEq I] in
theorem outside_fibre (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (k : Fin 3)
    (z : I) (b : Bool) (x : I) (r : Place) :
    liftSite E φ k z b x=.inr r ↔ route E φ k z b x=some r:=by
  unfold liftSite
  cases route E φ k z b x <;> simp [attach]

def share (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (k : Fin 3) (z : I) (b : Bool) :=
  push (liftSite E φ k z b) w

def deficit (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (z : I) (j : Fin 3) :=
  hub φ w j-fibreField E φ w z (core j)

theorem centre_share (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (k : Fin 3)
    (z : I) (b : Bool) (a : Fin 2) :
    share E φ w k z b (.inr (axis a))=deficit E φ w z (k+picked b a):=by
  have point (x) : liftSite E φ k z b x=.inr (axis a) ↔
      φ x=core (k+picked b a) ∧ ¬ E z x:=by
    rw [outside_fibre,route,label_centre]
    simp [contact]
  let j:=core (k+picked b a)
  have by_fibre : fibreField E φ w z j = push φ (fun i=>if E z i then w i else 0) j :=
    fibre_total φ (fun i=>if E z i then w i else 0) j
  change push (liftSite E φ k z b) w (.inr (axis a)) = push φ w j-fibreField E φ w z j
  rw [by_fibre,push,push,push,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : E z i
  · simp [point,a]
  · simp [point,a,j]

theorem total_centres (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (k : Fin 3)
    (z : I) (b : Bool) :
    share E φ w k z b (.inr (axis 0))+share E φ w k z b (.inr (axis 1))=gap E φ w k z:=by
  rw [centre_share,centre_share]
  cases b
  · change deficit E φ w z (k+1)+deficit E φ w z (k+2)=_
    unfold deficit gap coreDegree
    ring
  · change deficit E φ w z (k+2)+deficit E φ w z (k+1)=_
    unfold deficit gap coreDegree
    ring

theorem choose_face {k : Fin 3} {z : I} (pos : 0<gap E φ w k z) :
    ∃ b, 0<share E φ w k z b (.inr (axis 0)):=by
  have h:=total_centres E φ w k z false
  rw [centre_share,centre_share] at h
  by_cases a : 0<deficit E φ w z (k+1)
  · exact ⟨false,by rw [centre_share];exact a⟩
  · change deficit E φ w z (k+1)+deficit E φ w z (k+2)=_ at h
    refine ⟨true,?_⟩
    rw [centre_share]
    change 0<deficit E φ w z (k+2)
    linarith only [pos,h,a]

omit [DecidableEq I] in
theorem share_pos {K:Type} [DecidableEq K] (f : I→K) (pos : ∀ x,0<w x)
    {i : I} {j : K} (hf : f i=j) : 0<push f w j:=by
  have law (x:I) : 0 ≤ if f x=j then w x else 0 := by split <;> first | exact le_rfl | exact (pos _).le
  have eq : w i ≤ push f w j:=by
    have h':=single_le_sum (s:=univ) (fun x _=>law x) (mem_univ i)
    rwa [if_pos hf] at h'
  exact (pos i).trans_le eq

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.label_centre
#print axioms SparseHalfSuite.Graphon.Third.Six.outside_fibre
#print axioms SparseHalfSuite.Graphon.Third.Six.centre_share
#print axioms SparseHalfSuite.Graphon.Third.Six.total_centres
#print axioms SparseHalfSuite.Graphon.Third.Six.choose_face
#print axioms SparseHalfSuite.Graphon.Third.Six.share_pos
