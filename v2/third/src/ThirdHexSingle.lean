import ThirdHexBuyer
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


namespace Ground
variable (h : Ground E w t φ)
include h

theorem heavy (k : Fin 3) {z : I} (hz : φ z=core k) (live : RealEdge E φ k)
    (loss : 0<gap E φ w k z) : hub φ w k≤hub φ w (k+1) ∨ hub φ w k≤hub φ w (k+2) := by
  have full (l : Fin 3) (off : k≠l) (under : hub φ w l<hub φ w k) :
      fibreField E φ w z (core l)=hub φ w l:=by
    apply fibre_full
    intro x hx
    by_contra miss
    have none (u) (hu : φ u=core k) : ¬ E x u:=fun e=>
      miss (h.transfer k l live off hu hz hx (h.sy e))
    exact under.not_ge ((h.absent l k off.symm none).trans (h.gap_le _ hx))
  by_contra! less
  have a:=full _ ((by decide : ∀ i : Fin 3,i≠i+1) k) less.1
  have b:=full _ ((by decide : ∀ i : Fin 3,i≠i+2) k) less.2
  unfold gap coreDegree at loss
  linarith only [loss,a,b]

theorem single (k : Fin 3) {z : I} (hz : φ z=core k) (live : RealEdge E φ k)
    (loss : 0<gap E φ w k z) :
    gap E φ w k z≤7/150 ∨
    Purchase (wing φ w k) (wing φ w (k+1)) (wing φ w (k+2)) (hub φ w k) := by
  rcases le_or_gt (hub φ w k) (7/75) with little|big
  · left
    linarith only [little,h.loss _ live hz]
  right
  have nn (j) : 0≤wing φ w j:=(push_capacity φ h.law).1 _
  have f:=h.split (k+1)
  have g:=h.split (k+2)
  rw [show k+1+1=k+2 from (by decide : ∀ k : Fin 3,k+1+1=k+2) k,
      show k+1+2=k from (by decide : ∀ k : Fin 3,k+1+2=k) k] at f
  rw [show k+2+1=k from (by decide : ∀ k : Fin 3,k+2+1=k) k,
      show k+2+2=k+1 from (by decide : ∀ k : Fin 3,k+2+2=k+1) k] at g
  exact purchase (nn _) (nn _) (nn _) (h.split k)
    (by linarith only [f,g]) (by linarith only [f,g]) (h.heavy _ hz live loss)
    (h.outer _ live) big
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.heavy
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.single
