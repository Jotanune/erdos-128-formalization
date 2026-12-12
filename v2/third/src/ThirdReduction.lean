import ThirdHexagon
import ThirdSecond
import ThirdPalettes
import ThirdChvatalPositive
import Rigidity_OccurrenceBound

open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} {E : I → I → Prop}

/-- Properties of the nine measurable trace classes on a countable
sample, stated without requiring weights on the sample itself. -/
def HexagonalCase (E : I → I → Prop) : Prop :=
  ∃ (t : Fin 6 → I) (φ : I → Fin 9),
    (∀ i j,j∈Hexagon.near i ↔ E (t i) (t j)) ∧ Hexagon.Classes E t φ ∧
    (∀ i,∃ z, φ z=Hexagon.core i) ∧ (∃ i,Hexagon.RealEdge E φ i) ∧
    ∀ k,Hexagon.RealEdge E φ k → ∀ z z' x,φ z=Hexagon.core k → φ z'=Hexagon.core k →
      (φ x=Hexagon.core (k+1) ∨ φ x=Hexagon.core (k+2)) → (E z x ↔ E z' x)

def Split (E : I → I → Prop) := ThreeColours E ∨ ContainsChvatal E ∨ HexagonalCase E

theorem cycle_reduction [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maxi : MaximalTF E)
    (t : Fin 6→I) (labelled : ∀ i j,j∈Hexagon.near i ↔ E (t i) (t j))
    (two : ∀ x,(univ.filter (fun j=>E (t j) x)).card=2) : Split E := by
  obtain ⟨φ,m⟩:=Hexagon.classes_of_cycle sy tf maxi t labelled two
  by_cases hit : ContainsChvatal E
  · exact Or.inr (Or.inl hit)
  by_cases active : ∃ k,Hexagon.RealEdge E φ k
  · exact Or.inr (Or.inr ⟨t,φ,labelled,m,Hexagon.hubs_real m maxi labelled,active,
      fun k e _ _ _ a b => Six.hub_uniformity sy ir tf maxi m hit k e a b⟩)
  left
  refine ⟨Hexagon.colours ∘ φ,?_⟩
  intro x y he edge
  obtain ⟨k,⟨a,b⟩|⟨a,b⟩⟩:=Hexagon.opposing _ _ (Hexagon.off_diagonal _ _ he (m.edge _ _ edge))
  · exact active ⟨k,⟨x,a⟩,⟨y,b⟩,edge⟩
  · exact active ⟨k,⟨y,b⟩,⟨x,a⟩,sy edge⟩

theorem six_reduction [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maxi : MaximalTF E)
    (t : Fin 6→I) (two : ∀ x,(univ.filter (fun j=>E (t j) x)).card=2) : Split E := by
  let F (i j : Fin 6):=E (t i) (t j)
  have sym : Symmetric F:=fun _ _ h=>sy h
  have reg (i) : (univ.filter (F i)).card=2 := by
    rw [←two (t i)]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h=>sy h,fun h=>sy h⟩
  obtain ⟨π,r₀,r₁⟩:=SixCycle.anchored sym (fun i=>ir _) (fun i j k=>tf (t i) (t j) (t k)) reg
  let D (i j : Fin 6):=F (π i) (π j)
  obtain ⟨a,b,c,d,e,f,eq⟩:=SixCycle.read_tail (E:=D) (fun _ _ h=>sy h) (fun _=>ir _) r₀ r₁
  have rows (i : Fin 6) : (univ.filter (fun j=>SixCycle.tailTable a b c d e f i j=true)).card=2 := by
    have same : univ.filter (fun j=>SixCycle.tailTable a b c d e f i j=true)=univ.filter (D i) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      exact eq _ _
    rw [same]
    exact (rename_count (F (π i)) π).trans (reg _)
  obtain ⟨s,shape⟩:=SixCycle.six_comparisons a b c d e f rows
  let v:=(SixCycle.align s).trans π
  exact cycle_reduction sy ir tf maxi (t∘v) (fun i j=>(shape i j).trans (eq _ _))
    (fun x=>(rename_count (fun j=>E (t j) x) v).trans (two x))

theorem listed_reduction [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maxi : MaximalTF E)
    (t : Fin 12→I) (k : Fin 12) (lab : ∀ i j,j∈censusRows k i ↔ E (t i) (t j))
    (four : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4) : Split E := by
  fin_cases k
  · obtain ⟨v,hv,two⟩:=FirstOccurrence.six_witness sy tf maxi t lab four
    exact cycle_reduction sy ir tf maxi v (fun i j=>(Hexagon.cycle_neighbours i j).trans (hv i j)) two
  · exact (Second.witness_dichotomy sy ir tf maxi lab four).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inl (Palette.colourable sy tf t Palette.clean03 lab four)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean04 lab four)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean05 lab four)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean06 lab four)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean07 lab four)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean08 lab four)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean09 lab four)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean10 lab four)
  · exact Or.inr (Or.inl ⟨t,lab⟩)
  · exact Or.inl (Palette.colourable sy tf t Palette.clean12 lab four)

theorem twelve_reduction (catalogue : TwelveCensus) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (maxi : MaximalTF E)
    (t : Fin 12→I) (four : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4) : Split E := by
  let F (i j : Fin 12):=E (t i) (t j)
  have sym : Symmetric F:=fun _ _ h=>sy h
  have free : TriangleFree F:=fun i j k=>tf (t i) (t j) (t k)
  have r (i : Fin 12) : (univ.filter (F i)).card=4 := by
    rw [←four (t i)]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h=>sy h,fun h=>sy h⟩
  obtain ⟨k,π,shape⟩:=catalogue F sym (fun _=>ir _) free
    (occurrence_connected sym free (by decide) (by decide) r) r
  exact listed_reduction sy ir tf maxi (t∘π) k shape
    (fun x=>(rename_count (fun j=>E (t j) x) π).trans (four x))

theorem saturated_reduction (catalogue : TwelveCensus) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (maxi : MaximalTF E)
    {m : ℕ} (lo : 1≤m) (hi : m≤4) (t : Fin (3*m)→I)
    (exactly : ∀ x,(univ.filter (fun j=>E (t j) x)).card=m) : Split E := by
  let F (i j : Fin (3*m)):=E (t i) (t j)
  have same (i) : (univ.filter (F i)).card=m := by
    refine Eq.trans ?_ (exactly (t i))
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h=>sy h,fun h=>sy h⟩
  have total:=finite_occurrence_edges (E:=F) (fun _ _ h=>sy h) (fun _=>ir _)
  simp_rw [same] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at total
  have cases : m=2 ∨ m=4 := by interval_cases m <;> omega
  rcases cases with rfl|rfl
  · exact six_reduction sy ir tf maxi t exactly
  · exact twelve_reduction catalogue sy ir tf maxi t exactly
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.cycle_reduction
#print axioms SparseHalfSuite.Graphon.Third.six_reduction
#print axioms SparseHalfSuite.Graphon.Third.listed_reduction
#print axioms SparseHalfSuite.Graphon.Third.twelve_reduction
#print axioms SparseHalfSuite.Graphon.Third.saturated_reduction
