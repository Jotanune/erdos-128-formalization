import Main_CollectiveGraph
import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.Collective
open Minimum PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def mass (E : I→I→Prop) (f : V I) : ℝ := by
  classical
  exact (∑ i,∑ j,if E i j then f i*f j else 0)/2

def cutMass (E : I→I→Prop) (f : V I) (S : Finset I) : ℝ :=
  mass (fun i j=>E i j ∧ (i∈S ↔ j∈S)) f

def adjacency (E : I→I→Prop) : M I := by classical exact matrixOf E

omit [DecidableEq I] in
theorem mass_eq (E : I→I→Prop) (f : V I) : energy (adjacency E) f=mass E f := by
  classical
  change (∑ i,f i*(∑ j,(if E i j then (1:ℝ) else 0)*f j))/2=_
  unfold mass
  congr 1;apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro j _
  by_cases e : E i j <;> simp [e]

theorem cutMass_eq (E : I→I→Prop) (f : V I) (S : Finset I) :
    insideCost (adjacency E) f S=cutMass E f S := by
  classical
  unfold insideCost cutMass
  rw [mass_eq,mass_eq];unfold mass
  rw [←add_div,←sum_add_distrib]
  congr 1;apply sum_congr rfl;intro i _;rw [←sum_add_distrib];apply sum_congr rfl;intro j _
  by_cases e : E i j <;> by_cases si : i∈S <;> by_cases sj : j∈S <;> simp [e,si,sj,shore]

theorem energy_difference (E : I→I→Prop) (S : Finset I) (J : Set I) (a : I)
    (sym : Symmetric E) (ax : a∈S) (disj : ∀ b∈J,b∉S) (non : ∀ b∈J,¬E a b) (f : V I) :
    let X : Set I:=↑S
    let B:=Graph E X J a
    mass E f-mass B f=mass (Delete E X J a) f-mass (Star J a) f ∧
    cutMass B f S=cutMass E f S-mass (Delete E X J a) f := by
  classical
  intro X B
  have terms (i j : I) := edit_support E X J a sym ax disj non (i:=i) (j:=j)
  have terms' (i j : I) : (Star J a i j → ¬E i j ∧ ¬(i∈S ↔ j∈S)) ∧
      (Delete E X J a i j → E i j ∧ (i∈S ↔ j∈S)) := terms i j
  constructor
  · unfold mass;rw [←sub_div,←sub_div,←sum_sub_distrib,←sum_sub_distrib]
    congr 1;apply sum_congr rfl;intro i _;rw [←sum_sub_distrib,←sum_sub_distrib];apply sum_congr rfl;intro j _
    by_cases hit : Star J a i j
    · have old:=(terms' i j).1 hit
      have del : ¬Delete E X J a i j := fun e=>old.1 ((terms' i j).2 e).1
      simp [B,Graph,hit,old.1,del]
    · by_cases del : Delete E X J a i j
      · simp [B,Graph,hit,del,((terms' i j).2 del).1]
      · simp [B,Graph,hit,del]
  · unfold cutMass mass;rw [←sub_div,←sum_sub_distrib]
    congr 1;apply sum_congr rfl;intro i _;rw [←sum_sub_distrib];apply sum_congr rfl;intro j _
    by_cases hit : Star J a i j
    · have old:=(terms' i j).1 hit
      have del : ¬Delete E X J a i j := fun e=>old.1 ((terms' i j).2 e).1
      simp [B,Graph,hit,old.1,old.2,del]
    · by_cases del : Delete E X J a i j
      · have d:=(terms' i j).2 del;simp [B,Graph,hit,del,d.1,d.2]
      · simp [B,Graph,hit,del]
end
end SparseHalfSuite.Cuts.Collective
#print axioms SparseHalfSuite.Cuts.Collective.mass_eq
#print axioms SparseHalfSuite.Cuts.Collective.cutMass_eq
#print axioms SparseHalfSuite.Cuts.Collective.energy_difference
