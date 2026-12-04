import Rigidity_KonigEquality
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every maximum independent set in a biclique together with isolated
vertices contains all isolated vertices and an entire shore of the biclique. -/
theorem maximum_sides (E : I→J→Prop) (a : V I) (b : V J)
    (an : ∀ i,0<a i) (bn : ∀ j,0<b j)
    (complete : ∀ i j,(∃ t,E i t) → (∃ s,E s j) → E i j)
    (X : Finset I) (Y : Finset J) (anti : ∀ i∈X,∀ j∈Y,¬E i j)
    (maximum : ∀ (U : Finset I) (V : Finset J),(∀ i∈U,∀ j∈V,¬E i j) →
      (∑ i∈U,a i)+(∑ j∈V,b j)≤(∑ i∈X,a i)+∑ j∈Y,b j) :
    (X=univ ∧ ∀ j,j∈Y ↔ ¬∃ i,E i j) ∨ (Y=univ ∧ ∀ i,i∈X ↔ ¬∃ j,E i j) := by
  classical
  have addL (i : I) (safe : ∀ j∈Y,¬E i j) : i∈X := by
    by_contra miss
    have cap:=maximum (insert i X) Y (by intro k hk;rcases mem_insert.mp hk with rfl|old;exact safe;exact anti k old)
    rw [sum_insert miss] at cap;linarith only [cap,an i]
  have addR (j : J) (safe : ∀ i∈X,¬E i j) : j∈Y := by
    by_contra miss
    have cap:=maximum X (insert j Y) (by intro k hk t ht;rcases mem_insert.mp ht with rfl|old;exact safe k hk;exact anti k hk t old)
    rw [sum_insert miss] at cap;linarith only [cap,bn j]
  by_cases left : ∃ i∈X,∃ t,E i t
  · obtain ⟨i,ix,t,et⟩:=left
    have alone (j : J) (jy : j∈Y) : ¬∃ s,E s j := fun active=>anti i ix j jy (complete i j ⟨t,et⟩ active)
    refine Or.inl ⟨eq_univ_of_forall (fun k=>addL k (fun j jy e=>alone j jy ⟨k,e⟩)),?_⟩
    exact fun j=>⟨alone j,fun h=>addR j (fun k _ e=>h ⟨k,e⟩)⟩
  · have alone (i : I) (ix : i∈X) : ¬∃ t,E i t := fun hit=>left ⟨i,ix,hit⟩
    refine Or.inr ⟨eq_univ_of_forall (fun j=>addR j (fun k kx e=>alone k kx ⟨j,e⟩)),?_⟩
    exact fun i=>⟨alone i,fun h=>addL i (fun j _ e=>h ⟨j,e⟩)⟩
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.maximum_sides

