import Cayley_Bisection
import Mathlib.Data.Complex.Basic
open Finset R3Spectral
namespace SparseHalfSuite.Regular
noncomputable section
variable {G J : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]

/-- Row occupied by column i, and its sole nonzero coefficient. The product law is the
entrywise group representation law in this basis. -/
structure PhaseAction (G J : Type) [Group G] where
  perm : G → Equiv.Perm J
  phase : G → J → ℂ
  unit : ∀ g i,phase g i ≠ 0
  perm_mul : ∀ g h i,perm (g*h) i=perm g (perm h i)
  phase_mul : ∀ g h i,phase (g*h) i=phase h i * phase g (perm h i)

def phasesFour (z : ℂ) : Prop := z=1 ∨ z= -1 ∨ z=Complex.I ∨ z= -Complex.I

def columnSum (π : PhaseAction G J) (g : G) (i : J) : ℂ :=
  ∑ j, if π.perm g i=j then π.phase g i else 0

omit [Fintype G] [DecidableEq G] in
theorem single_column (π : PhaseAction G J) (g : G) (i : J) :
    columnSum π g i=π.phase g i := by simp [columnSum]

omit [Fintype G] [DecidableEq G] in
theorem convolution_column (π : PhaseAction G J) (S : Finset G) (e : J) {ev : ℝ}
    (central : ∀ j, (∑ s ∈ S, if π.perm s e=j then π.phase s e else 0) =
      if j=e then (ev:ℂ) else 0) (g : G) :
    ∑ s ∈ S, columnSum π (g*s) e = (ev:ℂ)*columnSum π g e := by
  simp only [single_column,π.phase_mul]
  calc
    _ = ∑ s ∈ S, ∑ j, (if π.perm s e=j then π.phase s e else 0)*π.phase g j := by
      apply Finset.sum_congr rfl
      intro s _
      simp [ite_mul]
    _ = ∑ j, (∑ s ∈ S, if π.perm s e=j then π.phase s e else 0)*π.phase g j := by
      rw [Finset.sum_comm];simp [Finset.sum_mul]
    _ = _ := by simp [central,ite_mul]

def realSign (z : ℂ) : ℝ := z.re+z.im

theorem fourth_sign {z : ℂ} (h : phasesFour z) : realSign z=1 ∨ realSign z= -1 := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [realSign]

omit [Fintype G] [DecidableEq G] in
theorem column_sign_mode (π : PhaseAction G J) (S : Finset G) (e : J) {ev : ℝ}
    (central : ∀ j, (∑ s ∈ S, if π.perm s e=j then π.phase s e else 0) =
      if j=e then (ev:ℂ) else 0) (mu : ∀ g, phasesFour (π.phase g e)) :
    let z := fun g => realSign (columnSum π g e)
    (∀ g,z g=1 ∨ z g= -1) ∧ ∀ g, (∑ s ∈ S,z (g*s))=ev*z g := by
  refine ⟨fun g=>by simpa only [single_column] using fourth_sign (mu g),fun g=>?_⟩
  have eq := convolution_column π S e central g
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  simp [Complex.mul_re,Complex.mul_im] at re im
  simp only [realSign,Finset.sum_add_distrib]
  linarith only [re,im]

theorem column_bisection (π : PhaseAction G J) (S : Finset G) (e : J) (A : M G) (hs : symm A)
    (sum_row : ∀ f : V G,∀ g,row A f g=∑ s ∈ S,f (g*s))
    {ev : ℝ} (neg : ev<0) (ps : PSD (diagShift A (fun _=>ev)))
    (central : ∀ j, (∑ s ∈ S, if π.perm s e=j then π.phase s e else 0) =
      if j=e then (ev:ℂ) else 0) (mu : ∀ g, phasesFour (π.phase g e)) :
    beta A (uniform G)=((S.card:ℝ)+ev)/(8*orderR G) := by
  have reg g : row A (fun _=>1) g=(S.card:ℝ) := by simp [sum_row]
  obtain ⟨sign,mode⟩ := column_sign_mode π S e central mu
  exact (bisection hs (Nat.cast_nonneg _) neg reg ps).2.mpr
    ⟨_,sign,fun g=>(sum_row _ g).trans (mode g)⟩

theorem signless_corollary {n d ev b : ℝ} (hn : 0<n)
    (sharp : b=(d+ev)/(8*n)) (published : d+ev≤(15/94)*n) : b≤15/752 := by
  rw [sharp];apply (div_le_iff₀ (by positivity)).mpr;linarith
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.single_column
#print axioms SparseHalfSuite.Regular.convolution_column
#print axioms SparseHalfSuite.Regular.fourth_sign
#print axioms SparseHalfSuite.Regular.column_sign_mode
#print axioms SparseHalfSuite.Regular.column_bisection
#print axioms SparseHalfSuite.Regular.signless_corollary
