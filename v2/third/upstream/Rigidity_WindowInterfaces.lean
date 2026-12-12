import Rigidity_WindowRealEdits

open MeasureTheory Set Filter Topology Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {k : ℕ}

theorem partition_capacity (c : ℝ → I) (hc : ∀ i, MeasurableSet (block c i)) :
    capacities (partMass levelMeasure c) := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  simpa [partMass,occupation,setIntegral_const] using occupation_total levelMeasure c hc (integrable_const (1:ℝ))

omit [Fintype J] in
theorem partition_push (c : ℝ → I) (hc : ∀ i,MeasurableSet (block c i)) (f : I → J)
    (hf : ∀ j, MeasurableSet (block (f ∘ c) j)) : push f (partMass levelMeasure c)=partMass levelMeasure (f ∘ c) := by
  classical
  funext j
  have b := block_integral levelMeasure c hc (integrable_const (1:ℝ)) (fun i => if f i=j then (1:ℝ) else 0)
  have eq : (fun x => (if f (c x)=j then (1:ℝ) else 0)*1) = (block (f ∘ c) j).indicator (fun _ => (1:ℝ)) := by
    funext x;by_cases h : f (c x)=j <;> simp [h,Set.indicator,block,Function.comp_def]
  rw [eq,integral_indicator_const _ (hf j)] at b
  simpa [push,partMass,occupation,setIntegral_const,ite_mul] using b.symm

/-- Refine the vertex partition by the target colours. The new real weights
are the actual intersections. Rectangular estimates now apply to a finite
weighted graph whose clone partitions preserve both marginals. -/
theorem step_edit_stability {g : WindowGraph} {w : V g.Sites} (P : Presentation g w)
    (H : M (Fin k)) (c : ℝ → Fin k) (hc : Measurable c) (mass : partMass levelMeasure c=uniform (Fin k))
    {η : ℝ} (pos : 0<η) (localRule : DiscreteEditAt H η)
    (close : (∫ x, |g.step P.label x-H (c x.1) (c x.2)| ∂(levelMeasure.prod levelMeasure))/2 < η) :
    beta (matrixOf g.rel) w ≤ 1/50 := by
  classical
  let I := g.Sites × Fin k
  let q (x : ℝ) : I := (P.label x,c x)
  letI : Nonempty I := ⟨q 0⟩
  have m : Measurable q := P.meas.prodMk hc
  have b (i : I) := m (measurableSet_singleton i)
  let v := partMass levelMeasure q
  have cap : capacities v := partition_capacity q b
  have first : push Prod.fst v = w := by
    rw [partition_push q b Prod.fst (fun a => P.meas (measurableSet_singleton a))]
    exact P.masses
  have second : push Prod.snd v=uniform (Fin k) := by
    rw [partition_push q b Prod.snd (fun a => hc (measurableSet_singleton a))]
    exact mass
  let E (i j : I) := g.rel i.1 j.1
  letI : DecidableRel E := fun i j => inferInstanceAs (Decidable (g.rel i.1 j.1))
  let M := editMatrix (matrixOf E) Prod.snd H
  have eq := block_energy levelMeasure q b M (integrable_const (1:ℝ))
  have once : occupation levelMeasure q (fun _ => (1:ℝ))=v := by
    funext a;simp [occupation,v,partMass,setIntegral_const]
  rw [once] at eq
  have bill : (∫ x, |g.step P.label x-H (c x.1) (c x.2)| ∂(levelMeasure.prod levelMeasure))/2 = energy M v := by
    simpa [M,WindowGraph.step,kernelEnergy,editMatrix,occupation,partMass,q,v,setIntegral_const] using eq
  have stable := real_edit_stability localRule E (fun _ _ h => g.sym h) (fun i => g.loopless i.1)
    (fun i j l => g.tri i.1 j.1 l.1) v cap Prod.snd
    (by intro a;rw [second];simpa [uniform,orderR] using pos) (bill ▸ close)
  have pull := ParityModel.complete_pullback (fun j : I => j.1) (matrixOf g.rel) cap
  rw [first] at pull
  rw [← pull]
  exact stable

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.partition_capacity
#print axioms SparseHalfSuite.Graphon.partition_push
#print axioms SparseHalfSuite.Graphon.step_edit_stability

