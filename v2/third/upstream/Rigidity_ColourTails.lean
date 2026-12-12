import Rigidity_ColourDegrees
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At every threshold the outgoing degree has the same tail on all three colours. -/
theorem equal_colour_tails (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (t : ℝ) :
    let d i := degree (μ.restrict (block c i)) W
    let H i := block c i ∩ {x | t<d (i+1) x}
    ∀ i j,μ.real (H i)=μ.real (H j) := by
  intro d H
  let L i := block c i \ H i
  have hm i : MeasurableSet (H i) := (col i).1.inter (measurableSet_lt measurable_const (measurable_degree _ wm))
  have lm i : MeasurableSet (L i) := (col i).1.diff (hm i)
  have size := three_colour_masses μ c col alpha
  have edge := oriented_colour_edge μ wm wb tr c col alpha reg
  have inside {i : Fin 3} {S : Set X} (sub : S⊆block c i) : noEdges μ W S S :=
    (col i).2.mono fun _ h h₁ h₂=>(h (sub h₁) (sub h₂)).le.not_gt
  have down (i : Fin 3) : μ.real (H (i+1))≤μ.real (H i) := by
    have cross : noEdges μ W (L i) (H (i+1)) := by
      filter_upwards [edge] with p oriented
      intro low high adj
      have l : c p.1=i := low.1
      have h : c p.2=i+1 := high.1
      have sm : d (i+1) p.1≤t := le_of_not_gt (fun gt=>low.2 ⟨l,gt⟩)
      have big : t<d ((i+1)+1) p.2 := high.2
      have f := oriented (h.trans (congrArg (fun j : Fin 3=>j+1) l.symm)) adj
      change d (c p.2+1) p.2≤d (c p.1+1) p.1 at f
      rw [l,h] at f;linarith
    have independent := independent_union μ (fun p=>(wb p).1) (lm i) (hm (i+1))
      (inside (fun _ z=>z.1)) cross (noEdges_swap μ sy cross) (inside (fun _ z=>z.1))
    have cap := (independent_le_alpha μ independent).trans_eq alpha
    have dis : Disjoint (L i) (H (i+1)) := by
      refine disjoint_left.mpr (fun x lx hx=>?_)
      have a : c x=i := lx.1
      have b : c x=i+1 := hx.1
      have ne : ∀ j : Fin 3,j≠j+1 := by decide
      exact ne i (a.symm.trans b)
    have sub : H i⊆block c i := inter_subset_left
    rw [measureReal_union dis (hm _)] at cap
    dsimp only [L] at cap
    rw [measureReal_diff sub (hm i) (measure_ne_top μ _),size] at cap
    linarith
  have a := down 0
  have b := down 1
  have e := down 2
  change μ.real (H 1)≤μ.real (H 0) at a
  change μ.real (H 2)≤μ.real (H 1) at b
  change μ.real (H 0)≤μ.real (H 2) at e
  have same (i : Fin 3) : μ.real (H i)=μ.real (H 0) := by
    fin_cases i
    · rfl
    · change μ.real (H 1)=μ.real (H 0);linarith only [a,b,e]
    · change μ.real (H 2)=μ.real (H 0);linarith only [a,b,e]
  exact fun i j=>(same i).trans (same j).symm
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.equal_colour_tails
