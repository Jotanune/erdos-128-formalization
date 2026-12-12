import Rigidity_PatternCompact
import Rigidity_GraphonWindow
import Rigidity_KernelFiniteMoments
import Rigidity_ExteriorIndependent
open MeasureTheory Set Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

theorem finite_pattern_step {g : WindowGraph} {w : V g.Sites} (P : Presentation g w)
    {α δ : ℝ} (low : ∀ i,δ≤row (matrixOf g.rel) w i)
    (high : ∀ S : Finset g.Sites,Independent g.rel S → value w S≤α) :
    AdmissibleKernel (g.step P.label) ∧ (∀ᵐ x ∂levelMeasure,δ≤degree levelMeasure (g.step P.label) x) ∧
    kernelAlpha levelMeasure (g.step P.label)≤α ∧ kernelBeta levelMeasure (g.step P.label)=beta (matrixOf g.rel) w := by
  classical
  let c:=P.label
  have eq : g.step c=ᵐ[levelMeasure.prod levelMeasure] (fun p=>matrixOf g.rel (c p.1) (c p.2)) := .rfl
  have bm i : MeasurableSet (block c i) := P.meas (measurableSet_singleton i)
  have sy := Deletion.matrix_triangle g.rel g.sym g.loopless g.tri
  have hs : ∀ p : ℝ×ℝ,g.step c p=g.step c p.swap := fun p=>sy.symmetry _ _
  have triangle (p : (ℝ×ℝ)×ℝ) : triangleTerm (g.step c) p=0 := by
    let i:=c p.1.1;let j:=c p.1.2;let k:=c p.2
    change matrixOf g.rel i j*matrixOf g.rel i k*matrixOf g.rel j k=0
    by_cases ij : g.rel i j <;> by_cases ik : g.rel i k
    · have jk : ¬g.rel j k := fun h=>g.tri i j k ij h (g.sym ik)
      simp [matrixOf,jk]
    all_goals simp [matrixOf, *]
  have adm : AdmissibleKernel (g.step c) := ⟨g.step_meas P.meas,g.step_range c,Eventually.of_forall hs,by simp_rw [triangle];simp⟩
  have deg:=(finite_model_moments levelMeasure c bm (matrixOf g.rel) eq).1
  have md : partMass levelMeasure c=w := P.masses
  rw [md] at deg
  obtain ⟨S,st,sa⟩:=independence_attained levelMeasure adm.meas
  have cap := independent_size levelMeasure c bm eq (q:=α) (fun J hj=>by
    rw [md];apply high;intro i hi j hJ e
    have old:=hj i hi j hJ;simp [matrixOf,e] at old) st
  refine ⟨adm,deg.mono (fun x hx=>hx ▸ low _),?_,?_⟩
  · rw [←sa];exact cap
  · rw [complete_kernel levelMeasure c P.meas _ eq,md]

theorem finite_marked_neighbours {J : Type} [Fintype J] {g : WindowGraph} {w : V g.Sites}
    (P : Presentation g w) (roots : J→g.Sites) {δ : ℝ}
    (low : ∀ j,δ≤row (matrixOf g.rel) w (roots j)) {m : ℕ}
    (cap : ∀ v,(Finset.univ.filter (fun j=>g.rel (roots j) v)).card≤m) :
    ∃ B : J→Set ℝ, (∀ j,stableSet levelMeasure (g.step P.label) (B j)) ∧
      (∀ j,δ≤levelMeasure.real (B j)) ∧ ∀ x,multiplicity B x≤(m:ℝ) := by
  classical
  let B (j : J) := P.label ⁻¹' {v | g.rel (roots j) v}
  have bm j : MeasurableSet (B j) := P.meas (Set.to_countable _).measurableSet
  have ind j : stableSet levelMeasure (g.step P.label) (B j) := ⟨bm j,Eventually.of_forall fun p hx hy=>by
    have skip : ¬g.rel (P.label p.1) (P.label p.2) := fun h=>g.tri (roots j) _ _ hx h (g.sym hy)
    simp [WindowGraph.step,matrixOf,skip]⟩
  have mass j : levelMeasure.real (B j)=row (matrixOf g.rel) w (roots j) := by
    let f (v : g.Sites) : ℝ:=if g.rel (roots j) v then 1 else 0
    have expr (x : ℝ) : (B j).indicator (fun _=>(1:ℝ)) x=f (P.label x) := by
      by_cases h : g.rel (roots j) (P.label x) <;> simp [Set.indicator,B,f,h]
    have integral:=finite_label_integral levelMeasure P.label (fun v=>P.meas (measurableSet_singleton v)) f
    simp_rw [←expr] at integral;rw [integral_indicator_const _ (bm j),smul_eq_mul,mul_one,P.masses] at integral
    exact integral
  refine ⟨B,ind,fun j=>(low j).trans (mass j).ge,fun x=>?_⟩
  rw [←pattern_size]
  have id : membershipPattern B x=Finset.univ.filter (fun j=>g.rel (roots j) (P.label x)) := by ext j;simp [membershipPattern,B]
  rw [id];exact_mod_cast cap (P.label x)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_pattern_step
#print axioms SparseHalfSuite.Graphon.finite_marked_neighbours
