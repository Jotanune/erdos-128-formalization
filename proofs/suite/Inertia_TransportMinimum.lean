import Inertia_WeightedHall
open Set Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def Plans (E : I→J→Prop) (a : V I) : Set (I×J→ℝ) :=
  {u | (∀ z,0≤u z ∧ u z≤a z.1) ∧ (∀ i,∑ j,u (i,j)=a i) ∧ (∀ z,¬E z.1 z.2 → u z=0)}

def incoming (u : I×J→ℝ) (j : J) := ∑ i,u (i,j)
def loss (b : V J) (u : I×J→ℝ) := ∑ j,(b j-incoming u j)^2

omit [Fintype I] in
theorem plan_of_rows (E : I→J→Prop) (a : V I) (u : I×J→ℝ) (non : ∀ z,0≤u z)
    (rows : ∀ i,∑ j,u (i,j)=a i) (edges : ∀ z,¬E z.1 z.2 → u z=0) : u∈Plans E a := by
  refine ⟨fun z=>⟨non z,?_⟩,rows,edges⟩
  rw [←rows z.1];exact single_le_sum (f:=fun j=>u (z.1,j)) (fun j _=>non _) (mem_univ z.2)

omit [Fintype I] in
theorem plans_compact (E : I→J→Prop) (a : V I) : IsCompact (Plans E a) := by
  let R : Set (I×J→ℝ):=⋂ i,{u | ∑ j,u (i,j)=a i}
  let Z : Set (I×J→ℝ):=⋂ z : I×J,⋂ (_ : ¬E z.1 z.2),{u | u z=0}
  have eq : Plans E a=Set.Icc (fun _=>0) (fun z=>a z.1) ∩ (R∩Z) := by
    ext x; simp only [Plans,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_Icc,R,Z,Set.mem_iInter]
    exact ⟨fun h=>⟨⟨fun z=>(h.1 z).1,fun z=>(h.1 z).2⟩,h.2⟩,fun h=>⟨fun z=>⟨h.1.1 z,h.1.2 z⟩,h.2⟩⟩
  rw [eq];apply isCompact_Icc.inter_right
  exact (isClosed_iInter (fun i=>isClosed_eq (continuous_finset_sum _ (fun j _=>continuous_apply (i,j))) continuous_const)).inter
    (isClosed_iInter fun z=>isClosed_iInter fun _=>isClosed_eq (continuous_apply z) continuous_const)

theorem plans_minimize (E : I→J→Prop) (a : V I) (b : V J) (non : ∀ i,0≤a i) (covered : ∀ i,∃ j,E i j) :
    ∃ u∈Plans E a,∀ v∈Plans E a,loss b u≤loss b v := by
  classical
  choose f edge using covered
  let v (z : I×J):=if z.2=f z.1 then a z.1 else 0
  have feasible : v∈Plans E a := by
    apply plan_of_rows
    · intro z;dsimp [v];split_ifs <;> first | exact non _ | rfl
    · intro i;simp [v]
    · rintro ⟨i,j⟩ miss
      have neq : j≠f i := fun h=>miss (h ▸ edge i)
      simp [v,neq]
  have cont : Continuous (loss (I:=I) b) := by unfold loss incoming;fun_prop
  obtain ⟨u,hu,small⟩:=(plans_compact E a).exists_isMinOn ⟨v,feasible⟩ cont.continuousOn
  exact ⟨u,hu,isMinOn_iff.mp small⟩
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.plan_of_rows
#print axioms SparseHalfSuite.Transport.plans_compact
#print axioms SparseHalfSuite.Transport.plans_minimize

