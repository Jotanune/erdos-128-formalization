import HexJoin
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

variable [DecidableEq I]
theorem last_strict (bmrs : Crown.OrdinaryAndrasfai) (obstruction : LastCase E w) :
    beta (matrixOf E) w < 1/50 := by
  obtain ⟨t,φ,k,h,live,alone,budget⟩:=obstruction
  obtain ⟨z,hz⟩:=h.hubs k
  obtain ⟨b,hb⟩:=choose_face (budget _ hz).1
  have setup:=h.setup k live alone hz b hb
  have coreProof:=h.core_sparse k (fun y hy=>(budget _ hy).1) bmrs
  have bound : share E φ w k z b (.inr (axis 0))+
        share E φ w k z b (.inr (axis 1))≤1/18 :=by
    rw [total_centres]
    linarith only [(budget _ hz).2]
  have result:=setup.published_small_centres coreProof bound
  rw [decomposition] at result
  exact (hom_bound _ (h.projection k live alone hz b) h.law).trans_lt result

theorem finite_split (bmrs : Crown.OrdinaryAndrasfai)
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (maxi : MaximalTF E)
    (law : capacities w) (positive : ∀ i,0<w i)
    (low : ∀ i,1/3≤row (matrixOf E) w i) (costly : 1/50≤beta (matrixOf E) w) :
    FourOccurrenceProperty E ∨ ThreeColours E := by
  rcases endpoint_reduced sy ir tf maxi law positive low costly with d|c|last
  · exact Or.inl d
  · exact Or.inr c
  · exact False.elim (costly.not_gt (last_strict bmrs last))

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.last_strict
#print axioms SparseHalfSuite.Graphon.Third.Six.finite_split
