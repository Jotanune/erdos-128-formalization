import Rigidity_KernelFiniteLaws
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J]

/-- A rectangle may have different row and column refinements. Their labels
are defined everywhere, but their values matter only on that rectangle. -/
structure InterfacePatch (X : Type) [MeasurableSpace X] where
  Left : Type
  Right : Type
  [lf : Fintype Left]
  [rf : Fintype Right]
  left : X→Left
  right : X→Right
  leftMeas : ∀ i,MeasurableSet (block left i)
  rightMeas : ∀ i,MeasurableSet (block right i)
  value : Left→Right→Bool

attribute [instance] InterfacePatch.lf InterfacePatch.rf

def InterfacePatch.constant (v : Bool) : InterfacePatch X where
  Left:=Unit
  Right:=Unit
  left:=fun _=>()
  right:=fun _=>()
  leftMeas:=by intro i;cases i;simp [block]
  rightMeas:=by intro i;cases i;simp [block]
  value:=fun _ _=>v

structure BinaryStep (μ : Measure X) (W : X×X→ℝ) where
  Sites : Type
  [finiteSites : Fintype Sites]
  tag : X→Sites
  measurableBlock : ∀ i,MeasurableSet (block tag i)
  adj : Sites→Sites→Bool
  model : ∀ᵐ p ∂(μ.prod μ), W p=if adj (tag p.1) (tag p.2) then 1 else 0
attribute [instance] BinaryStep.finiteSites

theorem finite_common_refinement (μ : Measure X) (W : X×X→ℝ) (c : X→J)
    (cm : ∀ i,MeasurableSet (block c i)) (D : J→J→InterfacePatch X)
    (localModel : ∀ i j,∀ᵐ p ∂(μ.prod μ),c p.1=i → c p.2=j →
        W p=if (D i j).value ((D i j).left p.1) ((D i j).right p.2) then 1 else 0) :
    Nonempty (BinaryStep μ W) := by
  classical
  let L:= (k : J×J)→(D k.1 k.2).Left
  let R:= (k : J×J)→(D k.1 k.2).Right
  let tag (x : X) : J×L×R:=(c x,(fun k=>(D k.1 k.2).left x),(fun k=>(D k.1 k.2).right x))
  let adj (s t : J×L×R):=(D s.1 t.1).value (s.2.1 (s.1,t.1)) (t.2.2 (s.1,t.1))
  have all:=ae_all_iff.mpr (fun i=>ae_all_iff.mpr (localModel i))
  refine ⟨⟨J×L×R,tag,?_,adj,all.mono (fun p h=>h _ _ rfl rfl)⟩⟩
  rintro ⟨i,l,r⟩
  have eq : block tag (i,l,r)=block c i ∩ (⋂ k : J×J,block (D k.1 k.2).left (l k)) ∩
      (⋂ k : J×J,block (D k.1 k.2).right (r k)) := by
    ext x;change tag x=(i,l,r) ↔ _
    simp only [Set.mem_inter_iff,Set.mem_iInter,block,Set.mem_setOf_eq,tag,Prod.mk.injEq]
    constructor
    · rintro ⟨a,b,c⟩;exact ⟨⟨a,congrFun b⟩,congrFun c⟩
    · rintro ⟨⟨a,b⟩,c⟩;exact ⟨a,funext b,funext c⟩
  rw [eq];exact ((cm i).inter (MeasurableSet.iInter (fun k : J×J=>(D k.1 k.2).leftMeas (l k)))).inter
    (MeasurableSet.iInter (fun k : J×J=>(D k.1 k.2).rightMeas (r k)))

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_common_refinement
