import Inertia_ArcBudget
import Inertia_ArcEmbedding
import Inertia_PathCut
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open PentagonForest Cuts Deletion
noncomputable section

structure CycleGraph {t : ℕ} [NeZero t] (E : (Fin t×Fin 5)→(Fin t×Fin 5)→Bool) : Prop where
  sym : ∀ i j,E i j=E j i
  triangle : ∀ u v z,E u v=true → E v z=true → E z u=true → False
  rim : ∀ i (a : Fin 5),E (i,a) (i,a+1)=true
  core : ∀ i s z,binaryGraph E (i,s) (i,z)≤modelKernel s z
  near : ∀ i j s z,i≠j → E (i,s) (j,z)=true → cyclicAdj i j

theorem induced_path {t m : ℕ} [NeZero t] (E : (Fin t×Fin 5)→(Fin t×Fin 5)→Bool) (cy : CycleGraph E)
    (ι : Fin m→Fin t) (inj : Function.Injective ι)
    (line : ∀ i j,cyclicAdj (ι i) (ι j) → i.val+1=j.val ∨ j.val+1=i.val) :
    PathGraph (fun a b=>E (ι a.1,a.2) (ι b.1,b.2)) where
  sym _ _ := cy.sym _ _
  triangle _ _ _ := cy.triangle _ _ _
  rim _ _ := cy.rim _ _
  core _ _ _ := cy.core _ _ _
  near i j s z neq edge := line i j (cy.near _ _ s z (fun h=>neq (inj h)) edge)

variable {n k : ℕ} [NeZero (n+k)]

/-- Use a contiguous cut and its two genuine boundary interfaces in the original cyclic graph. -/
theorem arc_halves (np : 0<n) (kp : 0<k) (r : Fin (n+k)) (p : V (Fin (n+k))) (hp : capacities p)
    (pos : ∀ i,0<p i) (E : (Fin (n+k)×Fin 5)→(Fin (n+k)×Fin 5)→Bool) (cy : CycleGraph E) :
    let l i := p (leftSite r i)
    let v j := p (rightSite r j)
    let a := ∑ i,l i
    let b := ∑ j,v j
    l (lastOf np)*v (firstOf kp)+l (firstOf np)*v (lastOf kp)≤2/5*(a*b) →
      ∃ g : Draw×Draw→V (Fin (n+k)×Fin 5),
        Centered (binaryGraph E) (fun z=>p z.1/5) (productLaw uniformTen uniformTen) g ∧
        beta (binaryGraph E) (fun z=>p z.1/5)≤1/50 := by
  intro l v a b budget
  let L (s : Fin n×Fin 5) := (leftSite r s.1,s.2)
  let R (s : Fin k×Fin 5) := (rightSite r s.1,s.2)
  let P s t := E (L s) (L t)
  let Q s t := E (R s) (R t)
  let D s t := E (L s) (R t)
  let corners := corner (lastOf np) (firstOf np) (firstOf kp) (lastOf kp)
  let e := arcIndex (n:=n) (k:=k) r
  let φ := labelledEquiv (T:=Fin 5) e
  have a0 : 0<a := (pos (leftSite r (firstOf np))).trans_le (single_le_sum (s:=univ) (f:=l) (fun i _=>hp.1 _) (mem_univ (firstOf np)))
  have b0 : 0<b := (pos (rightSite r (firstOf kp))).trans_le (single_le_sum (s:=univ) (f:=v) (fun i _=>hp.1 _) (mem_univ (firstOf kp)))
  have total : a+b=1 := by
    have mass := Equiv.sum_comp e p
    rw [Fintype.sum_sum_type,hp.2] at mass;exact mass
  have li : Function.Injective (leftSite (k:=k) r) := fun i j h=>Sum.inl.inj (e.injective (show e (.inl i)=e (.inl j) from h))
  have ri : Function.Injective (rightSite (n:=n) r) := fun i j h=>Sum.inr.inj (e.injective (show e (.inr i)=e (.inr j) from h))
  have pp := induced_path E cy _ li (left_path np kp r)
  have qq := induced_path E cy _ ri (right_path np kp r)
  have wire i j s t (edge : D (i,s) (j,t)=true) : corners i j=true := by
    have dis : leftSite r i≠rightSite r j := by intro h;have err := e.injective (show e (.inl i)=e (.inr j) from h);exact Sum.noConfusion err
    exact crossing_corner np kp r i j (cy.near _ _ s t dis edge)
  have ratio := normalized_links l v (fun _=>hp.1 _) (fun _=>hp.1 _) _ _ _ _ a0 b0 budget
  obtain ⟨f,law,_⟩ := physical_path_cut _ _ (normalize_mass l (fun _=>hp.1 _) rfl a0)
    (normalize_mass v (fun _=>hp.1 _) rfl b0) P Q pp qq D corners wire
    (fun s t u h j z=>cy.triangle _ _ _ h j ((cy.sym _ _).trans z)) ratio a0.le b0.le total
  let A := blockGraph (binaryGraph P) (binaryGraph Q) (fun s t=>bit (D s t))
  have adj : A=fun s t=>binaryGraph E (φ s) (φ t) := by
    funext s t;cases s with
    | inl i => cases t <;> rfl
    | inr j =>
      cases t with
      | inr i => rfl
      | inl i => change bit (E (L i) (R j))=bit (E (R j) (L i));rw [cy.sym]
  have weights : mixedMass a b (fun s : Fin n×Fin 5=>l s.1/a/5) (fun t : Fin k×Fin 5=>v t.1/b/5)=fun z=>p (φ z).1/5 := by
    funext z;cases z with
    | inl i => change a*(l i.1/a/5)=l i.1/5;field_simp;ring
    | inr j => change b*(v j.1/b/5)=v j.1/5;field_simp;ring
  change Centered A _ _ f at law
  rw [adj,weights] at law
  have original := reindex_centered φ (binaryGraph E) (fun z=>p z.1/5) _ f law
  exact ⟨_,original,law_implies_beta _ _ _ _ (forest_capacity p hp) (product_probability ten_law ten_law) original⟩
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.induced_path
#print axioms SparseHalfSuite.PentagonGluing.arc_halves

