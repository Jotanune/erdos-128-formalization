import Rigidity_WindowErase
import Rigidity_WindowInterfaces

open MeasureTheory Set Filter Topology Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction
noncomputable section

/-- Split each finite vertex cell at the independent set, then erase only the
marked square. The marked shore in the resulting finite weighted graph has
exactly its original mass. -/
theorem completion_from_approximation {W : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W) (S : MeasSet ℝ)
    (ind : stableSet levelMeasure W S.val) (lo : 3/8 < levelMeasure.real S.val) (hi : levelMeasure.real S.val ≤ 1/2)
    (input : DiscreteCompletion) (g : WindowGraph) (p : ℝ → g.Sites) (mp : Measurable p)
    {δ : ℝ} (cut : rectBound levelMeasure (fun x => W x-g.step p x) δ) :
    kernelBeta levelMeasure W ≤ levelMeasure.real S.val*(1/2-levelMeasure.real S.val)/2 + δ := by
  classical
  let I := g.Sites × Bool
  let b (x : ℝ) : Bool := if x ∈ S.val then true else false
  have bm : Measurable b := Measurable.ite S.property measurable_const measurable_const
  have mark : block b true=S.val := by ext x;simp [block,b]
  let q (x : ℝ) : I := (p x,b x)
  have qm : Measurable q := mp.prodMk bm
  have blocks (i : I) := qm (measurableSet_singleton i)
  let v := partMass levelMeasure q
  have cap : capacities v := partition_capacity q blocks
  let E (i j : I) := g.rel i.1 j.1 ∧ ¬(i.2=true ∧ j.2=true)
  let J := Finset.univ.filter (fun i : I => i.2 ∈ ({true} : Finset Bool))
  have Jmass : value v J = levelMeasure.real S.val := by
    have d := subset_mass (fun i : I => i.2) v ({true} : Finset Bool)
    rw [partition_push q blocks Prod.snd (fun a => bm (measurableSet_singleton a))] at d
    simpa [J,value,partMass,q,Function.comp_def,mark] using d
  have sm : Symmetric E := fun _ _ h => ⟨g.sym h.1,fun rev => h.2 ⟨rev.2,rev.1⟩⟩
  have irr : Irreflexive E := fun i h => g.loopless i.1 h.1
  have tri : TriangleFree E := fun i j l a a' a'' => g.tri i.1 j.1 l.1 a.1 a'.1 a''.1
  have st : Independent E J := by
    intro i hi j hj e
    exact e.2 ⟨by simpa [J] using hi,by simpa [J] using hj⟩
  have upper := completion_interior input E sm irr tri cap J st (Jmass ▸ lo) (Jmass ▸ hi)
  let U := eraseSquare S.val (g.step p)
  have pr : U = fun x => matrixOf E (q x.1) (q x.2) := by
    funext x
    by_cases a : x.1 ∈ S.val <;> by_cases d : x.2 ∈ S.val <;>
      simp only [U,eraseSquare,Set.indicator,Set.mem_compl_iff,Set.mem_prod,q,b,E,WindowGraph.step,matrixOf,a,d,if_true,if_false] <;> simp
  have um : Measurable U := (g.step_meas mp).indicator (S.property.prod S.property).compl
  have ur (x) : U x ∈ Set.Icc 0 1 := by
    rw [pr];change (if E (q x.1) (q x.2) then (1:ℝ) else 0) ∈ Set.Icc 0 1
    split <;> constructor <;> norm_num
  have compare := beta_cut_bound levelMeasure um hW.meas ur hW.range
    (erase_independent_square levelMeasure hW.meas hW.range (g.step_meas mp) (g.step_range p) ind cut)
  have exactB := complete_kernel levelMeasure q qm (matrixOf E) (Filter.EventuallyEq.of_eq pr)
  rw [exactB] at compare
  rw [Jmass] at upper
  linarith only [upper,(abs_le.mp compare).2]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.completion_from_approximation

