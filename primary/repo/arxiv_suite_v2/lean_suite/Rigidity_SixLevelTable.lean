import Rigidity_ThreeColourLevels
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.ColourWalk
noncomputable section

def paint (initial : Fin 3) (i : Fin 6):Fin 3:=initial+step i.val
def follows (i j : Fin 6) : Prop:=i<j ∧ paint 0 j=paint 0 i+1
instance (i j) : Decidable (follows i j):=by unfold follows;infer_instance
def levelAdj (i j : Fin 6) := follows i j ∨ follows j i
instance (i j) : Decidable (levelAdj i j):=by unfold levelAdj;infer_instance
def neighbours : Fin 6→Finset (Fin 6):=![{1,4},{0,2,5},{1,3},{2,4},{0,3,5},{1,4}]
theorem level_rows : ∀ i,univ.filter (levelAdj i)=neighbours i := by decide +kernel
theorem colour_shift : ∀ c i j,paint c j=paint c i+1 ↔ paint 0 j=paint 0 i+1 := by decide +kernel

def population (p : V (Fin 6)) (j : Fin 3):=∑ i with paint 0 i=j,p i
def degree (p : V (Fin 6)) (i : Fin 6):=∑ j∈neighbours i,p j
theorem populations : ∀ j : Fin 3,univ.filter (fun i=>paint 0 i=j)=(![{0,3},{1,4},{2,5}] : Fin 3→Finset (Fin 6)) j := by decide +kernel

/-- Zero trailing levels are allowed. The occupied levels form a prefix
and all three colours occur. Only four levels survive the opposite-edge
bounds; their weights are proportional to 1,2,2,1. -/
theorem four_levels (p : V (Fin 6)) (b r : Fin 3→ℝ) (bp : ∀ j,0<b j)
    (pn : ∀ i,0≤p i) (earlier : ∀ j i : Fin 6,i≤j → 0<p j → 0<p i)
    (mass : ∀ j,population p j=b j)
    (charged : ∀ i : Fin 6,0<p i → degree p i=(b 0+b 1+b 2)-2*b (paint 0 i)+r (paint 0 i))
    (two : ∃ k : Fin 3,r k=0 ∧ b (k+1)/2≤r (k+1) ∧ b (k+2)/2≤r (k+2)) :
    r 0=0 ∧ r 1=b 1/2 ∧ r 2=b 2/2 ∧ b 0=b 1 ∧ b 1=b 2 ∧
    p 0=b 0/2 ∧ p 1=b 0 ∧ p 2=b 0 ∧ p 3=b 0/2 ∧ p 4=0 ∧ p 5=0 := by
  have sm₀:=mass 0;have sm₁:=mass 1;have sm₂:=mass 2
  unfold population at sm₀ sm₁ sm₂;rw [populations] at sm₀ sm₁ sm₂
  change (∑ i∈({0,3}:Finset (Fin 6)),p i)=b 0 at sm₀
  change (∑ i∈({1,4}:Finset (Fin 6)),p i)=b 1 at sm₁
  change (∑ i∈({2,5}:Finset (Fin 6)),p i)=b 2 at sm₂
  simp (disch := decide) only [sum_insert,sum_singleton] at sm₀ sm₁ sm₂
  have h₂ : 0<p 2 := by
    by_cases h : 0<p 5
    · exact earlier 5 2 (by decide) h
    · linarith only [sm₂,bp 2,not_lt.mp h]
  have h₀:=earlier 2 0 (by decide) h₂;have h₁:=earlier 2 1 (by decide) h₂
  have q₀:=charged 0 h₀;have q₁:=charged 1 h₁;have q₂:=charged 2 h₂
  have q₃:=charged 3;have q₄:=charged 4;have q₅:=charged 5
  change (∑ i∈({1,4}:Finset (Fin 6)),p i)=_-2*b 0+r 0 at q₀
  change (∑ i∈({0,2,5}:Finset (Fin 6)),p i)=_-2*b 1+r 1 at q₁
  change (∑ i∈({1,3}:Finset (Fin 6)),p i)=_-2*b 2+r 2 at q₂
  change 0<p 3 → (∑ i∈({2,4}:Finset (Fin 6)),p i)=_-2*b 0+r 0 at q₃
  change 0<p 4 → (∑ i∈({0,3,5}:Finset (Fin 6)),p i)=_-2*b 1+r 1 at q₄
  change 0<p 5 → (∑ i∈({1,4}:Finset (Fin 6)),p i)=_-2*b 2+r 2 at q₅
  simp (disch := decide) only [sum_insert,sum_singleton] at q₀ q₁ q₂ q₃ q₄ q₅
  obtain ⟨k,zero,one,last⟩:=two
  rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) k with eq|eq|eq <;> subst k
  all_goals first | (change b 1/2≤r 1 at one; change b 2/2≤r 2 at last) | (change b 2/2≤r 2 at one; change b 0/2≤r 0 at last) | (change b 0/2≤r 0 at one; change b 1/2≤r 1 at last)
  all_goals
    by_cases h5 : 0<p 5
    · have h4:=earlier 5 4 (by decide) h5;have h3:=earlier 5 3 (by decide) h5
      exfalso;linarith only [q₀,q₁,q₂,q₃ h3,q₄ h4,q₅ h5,sm₀,sm₁,sm₂,zero,one,last,bp 0,bp 1,bp 2,h3,h4,h5]
    · have z5 : p 5=0:=le_antisymm (not_lt.mp h5) (pn _)
      by_cases h4 : 0<p 4
      · have h3:=earlier 4 3 (by decide) h4
        exfalso;linarith only [q₀,q₁,q₂,q₃ h3,q₄ h4,sm₀,sm₁,sm₂,zero,one,last,bp 0,bp 1,bp 2,h3,h4,z5,h₀,h₁,h₂]
      · have z4 : p 4=0:=le_antisymm (not_lt.mp h4) (pn _)
        by_cases h3 : 0<p 3
        · repeat' constructor
          all_goals linarith only [q₀,q₁,q₂,q₃ h3,sm₀,sm₁,sm₂,zero,one,last,bp 0,bp 1,bp 2,z5,z4,h3,h₀,h₁,h₂]
        · have z3 : p 3=0:=le_antisymm (not_lt.mp h3) (pn _)
          exfalso;linarith only [q₀,q₁,q₂,sm₀,sm₁,sm₂,zero,one,last,bp 0,bp 1,bp 2,z5,z4,z3]
end
end SparseHalfSuite.Graphon.ColourWalk
#print axioms SparseHalfSuite.Graphon.ColourWalk.level_rows
#print axioms SparseHalfSuite.Graphon.ColourWalk.colour_shift
#print axioms SparseHalfSuite.Graphon.ColourWalk.populations
#print axioms SparseHalfSuite.Graphon.ColourWalk.four_levels

