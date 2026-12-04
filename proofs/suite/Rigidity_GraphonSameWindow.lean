import Main_RegionalUnconditional
open MeasureTheory Set Filter Topology Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction FiniteCheck
noncomputable section

/-- A lower bound on independence in a finite weighted window passes to a
triangle-free graphon with the very same endpoints and the same energy bound. -/
theorem finite_window_to_kernel (sample : FiniteCutApproximation) {h B : ℝ}
    (finite : ∀ (g : WindowGraph) (w : V g.Sites),capacities w →
      ∀ J : Finset g.Sites,Independent g.rel J → h≤value w J → beta (matrixOf g.rel) w≤B)
    {W : ℝ×ℝ→ℝ} (hW : AdmissibleKernel W) (high : h≤kernelAlpha levelMeasure W) :
    kernelBeta levelMeasure W≤B := by
  classical
  by_contra! bad
  let δ := (kernelBeta levelMeasure W-B)/2
  obtain ⟨g,p,mp,cut⟩ := sample W hW δ (by dsimp [δ];linarith)
  obtain ⟨S,ind,ms⟩ := independence_attained levelMeasure hW.meas
  let bit (x : ℝ) : Bool := if x∈S.val then true else false
  have bm : Measurable bit := Measurable.ite S.property measurable_const measurable_const
  have marked : block bit true=S.val := by ext x;simp [block,bit]
  let n := 2*g.predOrder+1
  let e : (g.Sites×Bool) ≃ Fin (n+1) := Fintype.equivOfCardEq (by
    simp [WindowGraph.Sites,n,Fintype.card_prod];omega)
  let q (x : ℝ) := e (p x,bit x)
  let color (j : Fin (n+1)) := (e.symm j).2
  let vertex (j : Fin (n+1)) := (e.symm j).1
  have same : color ∘ q=bit := by funext x;simp [color,q]
  have qm : Measurable q := (measurable_of_finite e).comp (mp.prodMk bm)
  have blocks i := qm (measurableSet_singleton i)
  let v := partMass levelMeasure q
  have cap : capacities v := partition_capacity q blocks
  let J := Finset.univ.filter (fun i=>color i∈({true}:Finset Bool))
  have side : value v J=levelMeasure.real S.val := by
    have d := subset_mass color v ({true}:Finset Bool)
    rw [partition_push q blocks color (fun l=>by rw [same];exact bm (measurableSet_singleton l)),same] at d
    simpa [J,value,partMass,marked] using d
  let E (i j : Fin (n+1)) := g.rel (vertex i) (vertex j) ∧ ¬(color i=true ∧ color j=true)
  have sy : Symmetric E := fun _ _ z=>⟨g.sym z.1,fun rev=>z.2 ⟨rev.2,rev.1⟩⟩
  have ir : Irreflexive E := fun i z=>g.loopless _ z.1
  have tr : TriangleFree E := fun _ _ _ a b c=>g.tri _ _ _ a.1 b.1 c.1
  let G : WindowGraph := ⟨n,fun i j=>decide (E i j),by simpa using sy,by simpa using ir,by simpa using tr⟩
  have equalRel (i j : Fin (n+1)) : G.rel i j ↔ E i j := by simp [WindowGraph.rel,G]
  have st : Independent G.rel J := by
    intro i hi j hj edge
    exact ((equalRel i j).mp edge).2 ⟨by simpa [J] using hi,by simpa [J] using hj⟩
  have bound := finite G v cap J st (by rw [side,ms];exact high)
  let U := eraseSquare S.val (g.step p)
  have pr : U = fun x=>matrixOf G.rel (q x.1) (q x.2) := by
    funext x
    by_cases a : x.1∈S.val <;> by_cases b : x.2∈S.val <;>
      simp only [U,eraseSquare,Set.indicator,Set.mem_compl_iff,Set.mem_prod,q,bit,WindowGraph.step,
        matrixOf,equalRel,E,vertex,color,Equiv.symm_apply_apply,a,b,if_true,if_false] <;> simp
  have um : Measurable U := (g.step_meas mp).indicator (S.property.prod S.property).compl
  have ur (x) : U x∈Set.Icc 0 1 := by
    rw [pr];change (if G.rel (q x.1) (q x.2) then (1:ℝ) else 0)∈Set.Icc 0 1
    split <;> constructor <;> norm_num
  have comp := beta_cut_bound levelMeasure um hW.meas ur hW.range
    (erase_independent_square levelMeasure hW.meas hW.range (g.step_meas mp) (g.step_range p) ind cut)
  rw [complete_kernel levelMeasure q qm (matrixOf G.rel) (Filter.EventuallyEq.of_eq pr)] at comp
  dsimp [δ] at comp
  linarith only [bound,(abs_le.mp comp).2,bad]

/-- Joint finite and measurable stability with a single positive radius. -/
theorem same_independence_window (compactness : AlignedCompactness) (sample : FiniteCutApproximation)
    (pentagon : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Pentagon.adjacent) η)
    (petersen : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Petersen.adjacent) η) :
    ∃ ε : ℝ,0<ε ∧
      (∀ (g : WindowGraph) (w : V g.Sites),capacities w → 2/5-ε≤g.alpha w → beta (matrixOf g.rel) w≤1/50) ∧
      (∀ W,AdmissibleKernel W → 2/5-ε≤kernelAlpha levelMeasure W → kernelBeta levelMeasure W≤1/50) := by
  obtain ⟨ε,pos,finite⟩:=weighted_independence_window compactness sample
    Completion.discrete_completion_proved pentagon petersen
  refine ⟨ε,pos,?_,fun W hw h=>finite_window_to_kernel sample finite hw h⟩
  intro g w hw high
  obtain ⟨J,ind,m⟩:=g.alpha_witness w
  exact finite g w hw J ind (m ▸ high)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_window_to_kernel
#print axioms SparseHalfSuite.Graphon.same_independence_window
