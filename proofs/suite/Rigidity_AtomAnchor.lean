import Rigidity_AtomRectangles
import Rigidity_ColourIndependent
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem binary_neighbour_mass (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ} (wm : Measurable W)
    (x : X) (T : Set X) (bin : ∀ᵐ y ∂μ,W (x,y)=supportKernel W (x,y)) :
    μ.real (T∩neighbours W x)=degree (μ.restrict T) W x := by
  have sm : MeasurableSet (neighbours W x):=measurable_prodMk_left (measurable_edges wm)
  have read : ∀ᵐ y ∂μ.restrict T,W (x,y)=(neighbours W x).indicator (fun _=>(1:ℝ)) y := ae_restrict_of_ae bin
  change _=∫ y in T,W (x,y) ∂μ
  rw [integral_congr_ae read,integral_indicator_const _ sm,smul_eq_mul,mul_one,measureReal_restrict_apply sm,inter_comm]

/-- At every tied atom, a typical row splits the other two colours into four
equal parts. The induced rectangles alternate between zero and one. -/
theorem atom_anchor (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (binary : W=ᵐ[μ.prod μ] supportKernel W) (S : Fin 3→Set X) (sm : ∀ i,MeasurableSet (S i))
    {a : ℝ} (ap : 0<a) (mass : ∀ i,μ.real (S i)=2*a)
    (rows : ∀ i : Fin 3,∀ᵐ x ∂μ,x∈S i → degree (μ.restrict (S (i+1))) W x=a ∧ degree (μ.restrict (S (i+2))) W x=a) :
    ∃ x∈S 0,let N:=neighbours W x
      let B₀:=S 1∩N
      let B₁:=S 1 \ N
      let C₀:=S 2∩N
      let C₁:=S 2 \ N
      (μ.real B₀=a ∧ μ.real B₁=a ∧ μ.real C₀=a ∧ μ.real C₁=a) ∧
      rectangleValue μ W B₀ C₀ 0 ∧ rectangleValue μ W B₀ C₁ 1 ∧ rectangleValue μ W B₁ C₀ 1 ∧ rectangleValue μ W B₁ C₁ 0 := by
  have pos : 0<μ.real (S 0):=by rw [mass];linarith
  obtain ⟨x,hx,row,stable,bin⟩:=typical_in_part μ pos ((rows 0).and ((neighbours_stable μ wm wb triangle).and (Measure.ae_ae_of_ae_prod binary)))
  let N:=neighbours W x
  have nm : MeasurableSet N:=stable.1
  have part (T : Set X) : T∩N ∪ (T \ N)=T := by ext u;simp only [mem_union,mem_inter_iff,mem_diff];tauto
  have dis (T : Set X) : Disjoint (T∩N) (T \ N):=disjoint_left.mpr fun _ l r=>r.2 l.2
  have mb : μ.real (S 1∩N)=a:=(binary_neighbour_mass μ wm x (S 1) bin).trans (row hx).1
  have mc : μ.real (S 2∩N)=a:=(binary_neighbour_mass μ wm x (S 2) bin).trans (row hx).2
  have other (i : Fin 3) (half : μ.real (S i∩N)=a) : μ.real (S i \ N)=a := by
    have bill:=measureReal_union (μ:=μ) (dis (S i)) ((sm i).diff nm)
    rw [part,mass,half] at bill;linarith
  have empty : rectangleValue μ W (S 1∩N) (S 2∩N) 0:=stable.2.mono fun _ h b c=>h b.2 c.2
  have filled:=atom_square μ wm wb sy ((sm 1).inter nm) ((sm 1).diff nm) ((sm 2).inter nm) ((sm 2).diff nm)
    (dis _) (dis _) mb (other _ mb) mc (other _ mc) (by rw [part,part];exact (rows 1).mono fun _ r s=>(r s).1)
    (by rw [part,part];exact (rows 2).mono fun _ r s=>(r s).2) empty
  exact ⟨x,hx,⟨mb,other _ mb,mc,other _ mc⟩,empty,filled⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.binary_neighbour_mass
#print axioms SparseHalfSuite.Graphon.atom_anchor
