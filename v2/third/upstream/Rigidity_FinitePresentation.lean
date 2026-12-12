import Rigidity_WindowPresentation
import Rigidity_KernelFiniteMoments
open MeasureTheory Set Finset R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I] [DecidableEq I] [MeasurableSpace I]

omit [Fintype I] in
/-- Fill finitely many prescribed measurable cells. The spare label collects
the unused part of the reservoir, including its whole complement. -/
theorem fill_cells (μ : Measure X) [IsFiniteMeasure μ] (split : exactSubmass μ)
    (w : V I) (nn : ∀ i,0≤w i) (spare : I) (s : Finset I) (absent : spare∉s) (E : MeasSet X)
    (budget : (∑ i∈s,w i)≤μ.real E.val) :
    ∃ c : X→I,Measurable c ∧ (∀ x,c x∈s ∨ c x=spare) ∧
        ∀ j∈s,μ.real (E.val ∩ block c j)=w j := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty => exact ⟨fun _=>spare,measurable_const,fun _=>Or.inr rfl,by simp⟩
  | @insert i s fresh ih =>
    rw [Finset.sum_insert fresh] at budget
    have nd : i≠spare := fun h=>absent (h ▸ Finset.mem_insert_self i s)
    have sub : spare∉s := fun h=>absent (Finset.mem_insert_of_mem h)
    obtain ⟨A,ae,amount⟩:=split E (w i) ⟨nn i,by linarith only [budget,Finset.sum_nonneg (s:=s) (fun j _=>nn j)]⟩
    let D : Set X:=A.val
    let H : MeasSet X:=⟨E.val\D,E.property.diff A.property⟩
    have room : (∑ j∈s,w j)≤μ.real H.val := by
      change _≤μ.real (E.val\D);rw [measureReal_diff ae A.property,amount];linarith only [budget]
    obtain ⟨c,cm,ran,mass⟩:=ih sub H room
    let f (x : X) := if x∈D then i else c x
    have outside x : c x≠i := by
      rcases ran x with h|h
      · exact fun eq=>fresh (eq ▸ h)
      · exact fun eq=>nd (eq.symm.trans h)
    refine ⟨f,measurable_const.ite A.property cm,?_,?_⟩
    · intro x;by_cases a : x∈D
      · exact Or.inl (by simp [f,a])
      · rcases ran x with h|h
        · exact Or.inl (by simp [f,a,h])
        · exact Or.inr (by simp [f,a,h])
    · intro j hj
      rcases Finset.mem_insert.mp hj with same|old
      · subst j
        have eq : E.val∩block f i=D := by
          ext x;by_cases a : x∈D
          · simp [block,f,a,ae a]
          · simp [block,f,a,outside x]
        rw [eq,amount]
      · have ji : i≠j := fun e=>fresh (e.symm ▸ old)
        have eq : E.val∩block f j=H.val∩block c j := by
          ext x;by_cases a : x∈D <;> simp [H,block,f,a,ji]
        rw [eq,mass j old]

theorem finite_presentation (g : WindowGraph) (w : V g.Sites) (hw : capacities w) : Nonempty (Presentation g w) := by
  classical
  let z : g.Sites := 0
  let s:=Finset.univ.erase z
  have cmp : (∑ i∈s,w i)≤levelMeasure.real Set.univ := by
    have costs:=Finset.sum_erase_add (s:=Finset.univ) w (Finset.mem_univ z)
    rw [hw.2] at costs;change (∑ i∈Finset.univ.erase z,w i)≤_;simp only [measureReal_univ_eq_one];linarith only [costs,hw.1 z]
  obtain ⟨c,cm,_,masses⟩:=fill_cells levelMeasure unit_interval_submass w hw.1 z s (Finset.notMem_erase z _)
    ⟨Set.univ,MeasurableSet.univ⟩ cmp
  have bm i : MeasurableSet (block c i) := cm (measurableSet_singleton i)
  have pay i (nz : i≠z) : partMass levelMeasure c i=w i := by
    have h:=masses i (Finset.mem_erase.mpr ⟨nz,Finset.mem_univ _⟩);simpa [partMass] using h
  have same : (∑ i∈s,partMass levelMeasure c i)=∑ i∈s,w i :=
    Finset.sum_congr rfl fun i h=>pay i (Finset.mem_erase.mp h).1
  have sum:=finite_label_integral levelMeasure c bm (fun _=>1)
  simp only [integral_const,measureReal_univ_eq_one,one_smul,one_mul] at sum
  refine ⟨⟨c,cm,?_⟩⟩
  funext i;by_cases nz : i=z
  · subst i
    have A:=Finset.sum_erase_add (s:=Finset.univ) (partMass levelMeasure c) (Finset.mem_univ z)
    have B:=Finset.sum_erase_add (s:=Finset.univ) w (Finset.mem_univ z)
    change (∑ i∈Finset.univ.erase z,partMass levelMeasure c i)=_ at same
    linarith only [A,B,same,sum,hw.2]
  · exact pay i nz
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.fill_cells
#print axioms SparseHalfSuite.Graphon.finite_presentation
