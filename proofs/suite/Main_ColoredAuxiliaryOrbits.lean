import Main_ColoredCoreSigns
import Main_ColoredPentagon
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section

abbrev AuxMask (n : ℕ) := ((Fin n→Bool) × (Fin n→Fin n→Bool)) × (Fin n→Bool)
def auxPull {n : ℕ} (a : AuxMask n) (v : Fin n→Fin n) : AuxMask n :=
  ((a.1.1 ∘ v,fun i j=>a.1.2 (v i) (v j)),a.2 ∘ v)
def auxMean {n : ℕ} (F : AuxMask n→ℝ) (a : AuxMask n) :=
  symmetrize (fun v=>F (auxPull a v)) id
def auxObservation {n : ℕ} {I : Type} [DecidableEq I] (E : I→I→Prop) [DecidableRel E]
    (S H : Finset I) (u : Fin n→I) : AuxMask n := (observation E S u,fun i=>decide (u i∈H))

def legalAux {n : ℕ} (a : AuxMask n) : Prop :=
  (∀ i,a.1.2 i i=false) ∧ (∀ i j,a.1.2 i j=a.1.2 j i) ∧
  (∀ i j k,a.1.2 i j=true → a.1.2 j k=true → a.1.2 k i=false) ∧
  (∀ i,a.2 i=true → a.1.1 i=false)

def noMarkedPentagon {n : ℕ} (a : AuxMask n) : Prop :=
  ∀ i j k l m,a.1.2 i j=true → a.1.2 j k=true → a.1.2 k l=true → a.1.2 l m=true → a.1.2 m i=true →
  ¬(a.2 i=true ∧ a.2 j=true ∧ a.2 k=true ∧ a.2 l=true ∧ a.2 m=true)

theorem legal_aux_observation {I : Type} [DecidableEq I] [Fintype I] (E : I→I→Prop) [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E) (S H : Finset I)
    (out : H⊆Sᶜ) {n : ℕ} (u : Fin n→I) : legalAux (auxObservation E S H u) := by
  refine ⟨fun i=>decide_eq_false (ir _),fun i j=>?_,fun i j k a b=>?_,fun i h=>?_⟩
  · exact Bool.eq_iff_iff.mpr ⟨fun e=>decide_eq_true (sy (of_decide_eq_true e)),fun e=>decide_eq_true (sy (of_decide_eq_true e))⟩
  · exact decide_eq_false (tf _ _ _ (of_decide_eq_true a) (of_decide_eq_true b))
  · exact decide_eq_false (mem_compl.mp (out (of_decide_eq_true h)))

theorem physical_core_mask {I : Type} [DecidableEq I] [Fintype I] (E : I→I→Prop) [DecidableRel E]
    (tf : R4Sphere.TF (matrixOf E)) (w : V I) (hw : capacities w) (S : Finset I)
    (xp : 0<value w S) {n : ℕ} (u : Fin n→I) :
    noMarkedPentagon (auxObservation E S (levelMark (matrixOf E) w S (2/5)) u) := by
  let A:=matrixOf E
  let x:=value w S
  let ν i:=shore w S i/x
  have law : capacities ν:=by
    refine ⟨fun i=>div_nonneg (shore_nonneg hw S i) xp.le,?_⟩
    simp only [ν,div_eq_mul_inv,←sum_mul]
    rw [show (∑ i,shore w S i)=x by simp [x,shore,value],mul_inv_cancel₀ xp.ne']
  have price (i : Fin n) (mem : decide (u i∈levelMark A w S (2/5))=true) : 2/5<row A ν (u i):=by
    have pay:=(mem_filter.mp (of_decide_eq_true mem)).2
    have normalized : row A ν (u i)=row A (shore w S) (u i)/x:=by
      simp only [ν,row,div_eq_mul_inv,←mul_assoc,←sum_mul]
    rw [normalized,lt_div_iff₀ xp];exact pay
  intro i j k l m ij jk kl lm mi marked
  have edge {i j : Fin n} (e : decide (E (u i) (u j))=true) : A (u i) (u j)=1 := by
    simp only [A,matrixOf,if_pos (of_decide_eq_true e)]
  obtain ⟨a,b,c,d,e⟩:=marked
  exact heavy_has_no_pentagon A tf ν law _ _ _ _ _ (edge ij) (edge jk) (edge kl) (edge lm) (edge mi)
    ⟨price _ a,price _ b,price _ c,price _ d,price _ e⟩

theorem auxiliary_orbit_law {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (E : I→I→Prop) [DecidableRel E] (S H : Finset I) (w : V I) (hw : capacities w) {n : ℕ}
    (good : AuxMask n→Prop) (rep : K→AuxMask n)
    (cover : ∀ a,good a → ∃ k,∃ s : Equiv.Perm (Fin n),a=auxPull (rep k) s)
    (valid : ∀ u,good (auxObservation E S H u)) :
    ∃ assign : (Fin n→I)→K,capacities (typeMass (sample w n) assign) ∧
      ∀ F : AuxMask n→ℝ,average (typeMass (sample w n) assign) (fun k=>auxMean F (rep k))=
        average (sample w n) (fun u=>F (auxObservation E S H u)) := by
  classical
  choose key perm eq using fun u=>cover _ (valid u)
  refine ⟨key,type_law _ (sample_law w hw n) key,?_⟩
  intro F
  rw [type_integral,←expectation_symmetrize w (fun u=>F (auxObservation E S H u))]
  change (∑ u,sample w n u * _)=∑ u,sample w n u * _
  apply sum_congr rfl;intro u _
  have orig : auxMean F (auxObservation E S H u)=symmetrize (fun v=>F (auxObservation E S H v)) u:=rfl
  rw [←orig,eq u]
  apply congrArg (fun h=>sample w n u*h)
  exact (symmetrize_invariant (fun v=>F (auxPull (rep (key u)) v)) (perm u) id).symm
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.legal_aux_observation
#print axioms SparseHalfSuite.ColoredCuts.physical_core_mask
#print axioms SparseHalfSuite.ColoredCuts.auxiliary_orbit_law
