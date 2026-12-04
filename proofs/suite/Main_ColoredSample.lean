import Inertia_IndependentGlue
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section

def sample {I : Type} (w : V I) (n : ℕ) (u : Fin n→I) : ℝ := ∏ i,w (u i)

theorem sample_law {I : Type} [Fintype I] (w : V I) (hw : capacities w) (n : ℕ) :
    capacities (sample w n) := by
  classical
  refine ⟨fun u=>prod_nonneg fun i _=>hw.1 (u i),?_⟩
  change (∑ u : Fin n→I, ∏ i,w (u i))=1
  rw [←Fintype.prod_sum (fun (_ : Fin n) (i : I)=>w i)]
  simp [hw.2]

def observation {I : Type} (E : I→I→Prop) [DecidableRel E] (S : Finset I) [DecidableEq I]
    {n : ℕ} (u : Fin n→I) : (Fin n→Bool) × (Fin n→Fin n→Bool) :=
  (fun k=>decide (u k∈S),fun k l=>decide (E (u k) (u l)))

def typeMass {Ω C : Type} [Fintype Ω] [DecidableEq C] (π : V Ω) (key : Ω→C) (c : C) :=
  ∑ o,if key o=c then π o else 0

theorem type_integral {Ω C : Type} [Fintype Ω] [Fintype C] [DecidableEq C]
    (π : V Ω) (key : Ω→C) (f : C→ℝ) :
    average (typeMass π key) f=average π (fun o=>f (key o)) := by
  change (∑ c,(∑ o,if key o=c then π o else 0)*f c)=_
  simp_rw [sum_mul];rw [sum_comm]
  change _=∑ o,π o*f (key o)
  apply sum_congr rfl;intro o _
  simp [ite_mul]

theorem type_law {Ω C : Type} [Fintype Ω] [Fintype C] [DecidableEq C]
    (π : V Ω) (law : capacities π) (key : Ω→C) : capacities (typeMass π key) := by
  refine ⟨fun c=>sum_nonneg fun o _=>by split <;> simp [law.1 o],?_⟩
  have mass := type_integral π key (fun _=>1)
  simpa [average,law.2] using mass

theorem marginals_agree {Ω K C D : Type} [Fintype Ω] [Fintype K] [Fintype C]
    [Fintype D] [DecidableEq K] [DecidableEq C] [DecidableEq D] (π : V Ω)
    (base : Ω→K) (first : Ω→C) (second : Ω→D) (forget₁ : C→K) (forget₂ : D→K)
    (h₁ : ∀ o,forget₁ (first o)=base o) (h₂ : ∀ o,forget₂ (second o)=base o) (k : K) :
    typeMass (typeMass π first) forget₁ k=typeMass π base k ∧
    typeMass (typeMass π second) forget₂ k=typeMass π base k := by
  have push {B : Type} [Fintype B] [DecidableEq B] (refineKey : Ω→B) (forget : B→K)
      (compat : ∀ o,forget (refineKey o)=base o) :
      typeMass (typeMass π refineKey) forget k=typeMass π base k := by
    have test := type_integral π refineKey (fun b=>if forget b=k then 1 else 0)
    simpa [average,typeMass,mul_ite,compat] using test
  exact ⟨push first forget₁ h₁,push second forget₂ h₂⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.sample_law
#print axioms SparseHalfSuite.ColoredCuts.type_integral
#print axioms SparseHalfSuite.ColoredCuts.type_law
#print axioms SparseHalfSuite.ColoredCuts.marginals_agree
