import Rigidity_AtomLastColour
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

structure AtomHexagon (μ : Measure X) (W : X×X→ℝ) (S : Fin 3→Set X) (a : ℝ) where
  cell : Fin 3→Bool→Set X
  measurable : ∀ i p,MeasurableSet (cell i p)
  apart : ∀ i,Disjoint (cell i false) (cell i true)
  covers : ∀ i,cell i false∪cell i true=S i
  mass : ∀ i p,μ.real (cell i p)=a
  diagonal : ∀ i,stableSet μ W (S i)
  edges : ∀ i p q,rectangleValue μ W (cell i p) (cell (i+1) q) (if (p==q)!=(i==1) then 1 else 0)

theorem tied_atom_hexagon (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (binary : W=ᵐ[μ.prod μ] supportKernel W) (S : Fin 3→Set X) (stable : ∀ i,stableSet μ W (S i))
    {a : ℝ} (ap : 0<a) (mass : ∀ i,μ.real (S i)=2*a)
    (rows : ∀ i : Fin 3,∀ᵐ x ∂μ,x∈S i → degree (μ.restrict (S (i+1))) W x=a ∧ degree (μ.restrict (S (i+2))) W x=a) :
    Nonempty (AtomHexagon μ W S a) := by
  obtain ⟨x,_,sz,z,e,w,n⟩:=atom_anchor μ wm wb sy triangle binary S (fun i=>(stable i).1) ap mass rows
  let N:=neighbours W x
  let B:=S 1∩N
  let B':=S 1 \ N
  let C:=S 2∩N
  let C':=S 2 \ N
  have nm : MeasurableSet N:=measurable_prodMk_left (measurable_edges wm)
  have sm i:=(stable i).1
  have part (T : Set X) : T∩N ∪ (T \ N)=T := by ext u;simp only [mem_union,mem_inter_iff,mem_diff];tauto
  have dis (T : Set X) : Disjoint (T∩N) (T \ N):=disjoint_left.mpr fun _ l r=>r.2 l.2
  have bu : B∪B'=S 1:=part _
  have cu : C∪C'=S 2:=part _
  obtain ⟨P,Q,pm,qm,ds,pu,mp,mq,pb,pc,qb,qc⟩:=atom_last_colour μ wm wb sy triangle binary (S 0) B B' C C'
    (sm _) ((sm 1).inter nm) ((sm 1).diff nm) ((sm 2).inter nm) ((sm 2).diff nm) (dis _) (dis _)
    ap (mass 0) sz.1 sz.2.1 sz.2.2.1 sz.2.2.2 (by rw [bu,cu];exact rows 0)
    ((rows 1).mono fun _ r h=>(r h.1).2) e w
  let f : Fin 3→Bool→Set X:=![fun b=>if b then Q else P,fun b=>if b then B' else B,fun b=>if b then C' else C]
  refine ⟨⟨f,?_,?_,?_,?_,stable,?_⟩⟩
  · intro i p;fin_cases i <;> cases p <;> first | exact pm | exact qm | exact (sm 1).inter nm | exact (sm 1).diff nm | exact (sm 2).inter nm | exact (sm 2).diff nm
  · intro i;fin_cases i <;> first | exact ds | exact dis (S 1) | exact dis (S 2)
  · intro i;fin_cases i <;> first | exact pu | exact bu | exact cu
  · intro i p;fin_cases i <;> cases p <;> first | exact mp | exact mq | exact sz.1 | exact sz.2.1 | exact sz.2.2.1 | exact sz.2.2.2
  · intro i p q;fin_cases i <;> cases p <;> cases q
    all_goals first | exact pb.1 | exact pb.2 | exact qb.1 | exact qb.2 | exact z | exact e | exact w | exact n |
      exact rectangle_value_swap μ sy pc.1 | exact rectangle_value_swap μ sy pc.2 | exact rectangle_value_swap μ sy qc.1 | exact rectangle_value_swap μ sy qc.2
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.tied_atom_hexagon
