import Cayley_PhaseGenerator
open Finset R3Spectral
namespace SparseHalfSuite.Induced
open Regular Octagon
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def neighbors (S : Finset G) (g : G) := S.map (Equiv.mulLeft g).toEmbedding

omit [Fintype G] [DecidableEq G] in
theorem sum_neighbors {K : Type} [AddCommMonoid K] (S : Finset G) (g : G) (z : G→K) :
    (∑ j∈neighbors S g,z j)=∑ s∈S,z (g*s) := by simp [neighbors]

/-- Matrix coefficient of convolution on the identity coset, computed
from the actual coset representation induced by the character. -/
def ScalarColumn (H : Subgroup G) (χ : H→*ℂˣ) (S : Finset G) (ev : ℝ) : Prop := by
  classical
  let π := characterAction H χ
  let e := coset H 1
  exact ∀ j,(∑ s∈S,if π.perm s e=j then π.phase s e else 0)=if j=e then (ev:ℂ) else 0

def column (H : Subgroup G) (χ : H→*ℂˣ) (g : G) := (characterAction H χ).phase g (coset H 1)

omit [Fintype G] [DecidableEq G] in
theorem normalized_column (H : Subgroup G) (χ : H→*ℂˣ) : column H χ 1=1 := by
  have eq := (character_at_origin H χ 1).2
  simpa [column] using eq

omit [DecidableEq G] in
theorem character_equation (H : Subgroup G) (χ : H→*ℂˣ) (S : Finset G) {ev : ℝ}
    (scalar : ScalarColumn H χ S ev) (g : G) :
    (∑ j∈neighbors S g,column H χ j)=(ev:ℂ)*column H χ g := by
  classical
  letI : Fintype (Cosets H) := Fintype.ofFinite _
  rw [sum_neighbors]
  simpa only [single_column,column] using convolution_column (characterAction H χ) S (coset H 1) scalar g

theorem fourth_character (H : Subgroup G) (χ : H→*ℂˣ) (S : Finset G)
    (exponent : ∀ g : G,g^4=1) (A : M G) (hs : symm A)
    (rows : ∀ f : V G,∀ g,row A f g=∑ s∈S,f (g*s)) {ev : ℝ}
    (neg : ev<0) (ps : PSD (diagShift A (fun _=>ev))) (scalar : ScalarColumn H χ S ev) :
    beta A (uniform G)=((S.card:ℝ)+ev)/(8*orderR G) := by
  classical
  letI : Fintype (Cosets H) := Fintype.ofFinite _
  exact column_bisection (characterAction H χ) S (coset H 1) A hs rows neg ps scalar
    (fun g=>fourth_values _ (phase_order H χ 4 exponent g _))

theorem eighth_character (H : Subgroup G) (χ : H→*ℂˣ) (S : Finset G)
    (exponent : ∀ g : G,g^8=1) (A : M G) (hs : symm A)
    (rows : ∀ f : V G,∀ g,row A f g=∑ s∈S,f (g*s)) {ev : ℝ}
    (ps : PSD (diagShift A (fun _=>ev))) (irr : ∀ q : ℚ,ev≠(q:ℝ))
    (scalar : ScalarColumn H χ S ev) :
    ∃ (a b : ℤ),0<b ∧ ev=(a:ℝ)-b*Real.sqrt 2 ∧
      ∃ z : V G,(∀ i,z i=1 ∨ z i= -1) ∧ (∑ i,z i)=0 ∧
      ∀ ε : ℝ,ε=1 ∨ ε= -1 →
        (fun i=>(1+ε*z i)/(2*orderR G))∈halves (uniform G) ∧
        energy A (fun i=>(1+ε*z i)/(2*orderR G))=((S.card:ℝ)+a-b)/(8*orderR G) := by
  have rn (f : V G) (g : G) := (rows f g).trans (sum_neighbors S g f).symm
  have ray := character_equation H χ S scalar
  obtain ⟨θ,a,b,labels,pos,eq⟩ := normalized_octagon A (neighbors S) rn (column H χ) 1
    (normalized_column H χ) (fun g=>phase_order H χ 8 exponent g _) ev ps irr ray
  obtain ⟨m,balanced⟩ := induced_frequencies H χ θ labels (genuine_phase _ _ ray irr)
  have degree g : row A (fun _=>1) g=(S.card:ℝ) := by simp [rows]
  exact ⟨a,b,pos,eq,octagonal_shores A hs (neighbors S) _ rn degree θ m balanced a b
    (fun i=>by simpa only [labels,←eq] using ray i)⟩
end
end SparseHalfSuite.Induced
#print axioms SparseHalfSuite.Induced.sum_neighbors
#print axioms SparseHalfSuite.Induced.normalized_column
#print axioms SparseHalfSuite.Induced.character_equation
#print axioms SparseHalfSuite.Induced.fourth_character
#print axioms SparseHalfSuite.Induced.eighth_character
