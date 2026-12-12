import Rigidity_KonigSides
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section

structure CentreBlock (I J Z : Type) [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J]
    (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J) (c : V Z) (X : Z→Finset I) (Y : Z→Finset J) : Prop where
  positiveL : ∀ i,0<a i
  positiveR : ∀ j,0<b j
  anti : ∀ z,∀ i∈X z,∀ j∈Y z,¬E i j
  maximum : ∀ z (U : Finset I) (V' : Finset J),(∀ i∈U,∀ j∈V',¬E i j) →
    (∑ i∈U,a i)+(∑ j∈V',b j)≤(∑ i∈X z,a i)+∑ j∈Y z,b j
  row : ∀ i,(∑ j with E i j,b j)+(∑ z with i∈X z,c z)=∑ z,c z
  col : ∀ j,(∑ i with E i j,a i)+(∑ z with j∈Y z,c z)=∑ z,c z

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J]

def omitted (a : V I) (b : V J) (X : Finset I) (Y : Finset J) := (∑ i∈Xᶜ,a i)+∑ j∈Yᶜ,b j

theorem block_price {E : I→J→Prop} [DecidableRel E] {a : V I} {b : V J} {c : V Z}
    {X : Z→Finset I} {Y : Z→Finset J} (h : CentreBlock I J Z E a b c X Y)
    (edge : ∃ i j,E i j) (z : Z) :
    (∑ k,c k)/2≤omitted a b (X z) (Y z) ∧
    (omitted a b (X z) (Y z)=(∑ k,c k)/2 →
      ∀ i j,(∃ t,E i t) → (∃ s,E s j) → E i j) := by
  obtain ⟨u,plan,tight,sl,st⟩:=maximum_neighbour_transport E a b (fun i=>(h.positiveL i).le) (fun j=>(h.positiveR j).le) X Y h.anti h.maximum
  have saturated:=opposite_saturation E a b c h.positiveL h.positiveR X Y u plan sl st h.row h.col
  have energy:=opposite_energy_identity E a b c X Y u h.row h.col tight
  have bound:=opposite_capacity_square E a b u plan saturated
  let r:=∑ j,incoming u j
  have pos : 0<r := by
    obtain ⟨i,j,e⟩:=edge
    have cap : incoming u j≤r := single_le_sum (f:=incoming u) (fun t _=>sum_nonneg fun k _=>plan.1 _) (mem_univ j)
    rw [(saturated i j e).2] at cap;exact (h.positiveR j).trans_le cap
  have value : r=omitted a b (X z) (Y z):=tight z
  rw [←value]
  change oppositeEnergy E a b=(∑ k,c k)*r/2 at energy
  change oppositeEnergy E a b≤r^2 at bound
  constructor
  · apply le_of_mul_le_mul_right (a:=r) _ pos
    calc
      _ = oppositeEnergy E a b := by rw [energy];ring
      _ ≤ _ := by simpa [pow_two] using bound
  · intro equality i j x y
    apply tight_biclique E a b h.positiveL h.positiveR u plan saturated _ x y
    change oppositeEnergy E a b=r^2
    rw [energy,equality];ring

variable {K L : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

/-- At one hub vertex the two omitted weights exhaust the hub. Each
nonempty block uses half its mass, so both nonisolated bipartite graphs
are complete. -/
theorem two_active_blocks {E : I→J→Prop} [DecidableRel E] {F : K→L→Prop} [DecidableRel F]
    {a : V I} {b : V J} {d : V K} {e : V L} {c : V Z}
    {X : Z→Finset I} {Y : Z→Finset J} {U : Z→Finset K} {V' : Z→Finset L}
    (first : CentreBlock I J Z E a b c X Y) (second : CentreBlock K L Z F d e c U V')
    (ef : ∃ i j,E i j) (es : ∃ i j,F i j) (z : Z)
    (budget : (∑ i,a i)+(∑ j,b j)+(∑ k,d k)+(∑ l,e l)
       = (∑ i∈X z,a i)+(∑ j∈Y z,b j)+(∑ k∈U z,d k)+(∑ l∈V' z,e l)+(∑ s,c s)) :
    (∀ i j,(∃ t,E i t) → (∃ s,E s j) → E i j) ∧ (∀ i j,(∃ t,F i t) → (∃ s,F s j) → F i j) := by
  obtain ⟨floor₁,one⟩:=block_price first ef z
  obtain ⟨floor₂,two⟩:=block_price second es z
  have total : omitted a b (X z) (Y z)+omitted d e (U z) (V' z)=∑ s,c s := by
    unfold omitted
    linarith only [budget,sum_add_sum_compl (X z) a,sum_add_sum_compl (Y z) b,
      sum_add_sum_compl (U z) d,sum_add_sum_compl (V' z) e]
  exact ⟨one (by linarith only [floor₁,floor₂,total]),two (by linarith only [floor₁,floor₂,total])⟩
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.block_price
#print axioms SparseHalfSuite.Transport.two_active_blocks

