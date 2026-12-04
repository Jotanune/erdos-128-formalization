import Cayley_InducedBasis
import Cayley_RegularBlock
open Finset R3Spectral
namespace SparseHalfSuite.Regular
open Induced
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem least_character (A : M G) (S : Finset G)
    (rows : ∀ f : V G,∀ g,row A f g=∑ s∈S,f (g*s))
    (central : CentralSet S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S)
    {r : ℕ} (period : ∀ g : G,g^(2^r)=1)
    {ev : ℝ} (eig : ∃ f : V G,f≠0 ∧ ∀ g,row A f g=ev*f g) :
    ∃ (H : Subgroup G) (χ : H→*ℂˣ),ScalarColumn H χ S ev := by
  classical
  obtain ⟨U,nu,stable,cost,simple⟩ := least_regular_block A S rows central inverse eig
  obtain ⟨H,χ,F,inj,range,conj⟩ := monomial_basis (translationAction (G:=G)) U nu stable simple period
  let T := characterAction H χ
  let e := coset H 1
  let b (i : Cosets H) : ℂ := if i=e then 1 else 0
  have inside : F b∈U := range ▸ LinearMap.mem_range_self _ _
  have equation := cost (F b) inside
  have rep (g : G) : translate g (F b)=F (act T g b) := conj g b
  simp_rw [rep] at equation
  rw [←map_sum,←map_smul] at equation
  have vec := inj equation
  refine ⟨H,χ,?_⟩
  intro j
  have atEntry (s : G) : act T s b j=(if T.perm s e=j then T.phase s e else 0) := by
    obtain ⟨i,hi⟩ := (T.perm s).surjective j
    rw [←hi,act_at];by_cases h : i=e
    · simp [b,h]
    · simp [b,h,Ne.symm h]
  have entry := congrFun vec j
  simpa [sum_apply,atEntry,b,mul_ite,e,T] using entry

theorem fourth_central (A : M G) (hs : symm A) (S : Finset G)
    (rows : ∀ f : V G,∀ g,row A f g=∑ s∈S,f (g*s))
    (central : CentralSet S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S) (period : ∀ g : G,g^4=1)
    {ev : ℝ} (neg : ev<0) (ps : PSD (diagShift A (fun _=>ev)))
    (eig : ∃ f : V G,f≠0 ∧ ∀ g,row A f g=ev*f g) :
    beta A (uniform G)=((S.card:ℝ)+ev)/(8*orderR G) := by
  obtain ⟨H,χ,sc⟩ := least_character A S rows central inverse (r:=2) period eig
  exact fourth_character H χ S period A hs rows neg ps sc

theorem eighth_central (A : M G) (hs : symm A) (S : Finset G)
    (rows : ∀ f : V G,∀ g,row A f g=∑ s∈S,f (g*s))
    (central : CentralSet S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S) (period : ∀ g : G,g^8=1)
    {ev : ℝ} (ps : PSD (diagShift A (fun _=>ev)))
    (eig : ∃ f : V G,f≠0 ∧ ∀ g,row A f g=ev*f g) (irr : ∀ q : ℚ,ev≠(q:ℝ)) :
    ∃ (a b : ℤ),0<b ∧ ev=(a:ℝ)-b*Real.sqrt 2 ∧
      ∃ z : V G,(∀ i,z i=1 ∨ z i= -1) ∧ (∑ i,z i)=0 ∧
      ∀ ε : ℝ,ε=1 ∨ ε= -1 →
        (fun i=>(1+ε*z i)/(2*orderR G))∈halves (uniform G) ∧
        energy A (fun i=>(1+ε*z i)/(2*orderR G))=((S.card:ℝ)+a-b)/(8*orderR G) := by
  obtain ⟨H,χ,sc⟩ := least_character A S rows central inverse (r:=3) period eig
  exact eighth_character H χ S period A hs rows ps irr sc
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.least_character
#print axioms SparseHalfSuite.Regular.fourth_central
#print axioms SparseHalfSuite.Regular.eighth_central
