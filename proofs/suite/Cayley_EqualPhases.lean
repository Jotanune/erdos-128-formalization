import Cayley_OctagonConjugate
open Finset R3Spectral
namespace SparseHalfSuite.Octagon
open Regular
noncomputable section

theorem vertex_successor (i : Fin 8) : vertex (i+1)=vertex 1*vertex i := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst i
  all_goals simp only [show (0:Fin 8)+1=1 by decide,show (1:Fin 8)+1=2 by decide,show (2:Fin 8)+1=3 by decide,show (3:Fin 8)+1=4 by decide,show (4:Fin 8)+1=5 by decide,show (5:Fin 8)+1=6 by decide,show (6:Fin 8)+1=7 by decide,show (7:Fin 8)+1=0 by decide]
  all_goals apply Complex.ext
  all_goals norm_num [vertex,Complex.mul_re,Complex.mul_im] <;> nlinarith only [sq]

theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  have re := congrArg Complex.re h
  have im := congrArg Complex.im h
  have positive : 0<Real.sqrt 2 := by positivity
  have small : Real.sqrt 2<2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),sq_nonneg (Real.sqrt 2-1)]
  have split (t : Fin 8) : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases split i with l|l|l|l|l|l|l|l <;> subst i
  all_goals rcases split j with r|r|r|r|r|r|r|r <;> subst j
  all_goals first | rfl | (exfalso;norm_num [vertex] at re im <;> linarith only [re,im,positive,small])

theorem equal_fibres {I : Type} [Fintype I] (θ : I→Fin 8) (p : Equiv.Perm I)
    (step : ∀ i,θ (p i)=θ i+1) : ∃ m : ℕ,∀ t,(univ.filter (fun i=>θ i=t)).card=m := by
  classical
  let f (t : Fin 8) := (univ.filter (fun i=>θ i=t)).card
  have next (t : Fin 8) : f t=f (t+1) := by
    let eqv : {i : I // θ i=t}≃{i : I // θ i=t+1} :=
      { toFun := fun i=>⟨p i,by rw [step,i.property]⟩
        invFun := fun i=>⟨p.symm i,by
          have h := step (p.symm i);rw [p.apply_symm_apply,i.property] at h
          exact add_right_cancel h.symm⟩
        left_inv := fun i=>Subtype.ext (p.symm_apply_apply _)
        right_inv := fun i=>Subtype.ext (p.apply_symm_apply _) }
    simpa [f,Fintype.card_subtype] using Fintype.card_congr eqv
  refine ⟨f 0,fun t=>?_⟩
  have e1 : f 1=f 0 := (next 0).symm
  have e2 : f 2=f 0 := (next 1).symm.trans e1
  have e3 : f 3=f 0 := (next 2).symm.trans e2
  have e4 : f 4=f 0 := (next 3).symm.trans e3
  have e5 : f 5=f 0 := (next 4).symm.trans e4
  have e6 : f 6=f 0 := (next 5).symm.trans e5
  have e7 : f 7=f 0 := (next 6).symm.trans e6
  have split : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases split with h|h|h|h|h|h|h|h <;> subst t <;> first | rfl | assumption

theorem column_fibres {G J : Type} [Group G] [Fintype G] [Fintype J] [DecidableEq J]
    (π : PhaseAction G J) (e : J) (θ : G→Fin 8) (phases : ∀ g,π.phase g e=vertex (θ g))
    (h : G) (stabilizer : π.perm h e=e) (generator : π.phase h e=vertex 1) :
    ∃ m : ℕ,∀ t,(univ.filter (fun i=>θ i=t)).card=m := by
  let p : Equiv.Perm G :=
    { toFun := fun g=>g*h
      invFun := fun g=>g*h⁻¹
      left_inv := fun g=>by simp [mul_assoc]
      right_inv := fun g=>by simp [mul_assoc] }
  apply equal_fibres θ p
  intro g;apply vertex_injective
  change vertex (θ (g*h))=_
  rw [←phases,π.phase_mul,stabilizer,generator,phases,vertex_successor]
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.vertex_successor
#print axioms SparseHalfSuite.Octagon.vertex_injective
#print axioms SparseHalfSuite.Octagon.equal_fibres
#print axioms SparseHalfSuite.Octagon.column_fibres
