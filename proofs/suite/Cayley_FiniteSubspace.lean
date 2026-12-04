import Cayley_Convolution
open Finset
namespace SparseHalfSuite.Regular
noncomputable section
variable {I : Type} [Fintype I]

def idx (i : I) := (Fintype.equivFin I i).val
def clearTo (r : ℕ) (x : I→ℂ) := ∀ j,idx j<r → x j=0
def leadSet (U : Submodule ℂ (I→ℂ)) : Finset I := by
  classical
  exact univ.filter (fun i=>∃ x∈U,clearTo (idx i) x ∧ x i≠0)

theorem leads_mono {U W : Submodule ℂ (I→ℂ)} (incl : U≤W) : leadSet U⊆leadSet W := by
  classical
  intro i hi
  obtain ⟨_,x,hx,c,nz⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,x,incl hx,c,nz⟩

theorem leads_separate {U W : Submodule ℂ (I→ℂ)} (incl : U≤W) (same : leadSet W⊆leadSet U) : W≤U := by
  classical
  let n := Fintype.card I
  have bound j : idx j<n := (Fintype.equivFin I j).isLt
  have cancel (k : ℕ) : ∀ r,n≤r+k → ∀ x∈W,clearTo r x → x∈U := by
    induction k with
    | zero =>
      intro r h x _ c
      have z : x=0 := funext (fun j=>c j (by have := bound j;omega))
      rw [z];exact U.zero_mem
    | succ k ih =>
      intro r h x hx c
      by_cases endpt : n≤r
      · have z : x=0 := funext (fun j=>c j (lt_of_lt_of_le (bound j) endpt))
        rw [z];exact U.zero_mem
      let i := (Fintype.equivFin I).symm ⟨r,lt_of_not_ge endpt⟩
      have atR : idx i=r := by simp [idx,i]
      have unique j (atJ : idx j=r) : j=i := (Fintype.equivFin I).injective (Fin.ext (atJ.trans atR.symm))
      by_cases zero : x i=0
      · apply ih (r+1) (by omega) x hx
        intro j hj
        by_cases small : idx j<r
        · exact c j small
        · rw [unique j (by omega)];exact zero
      have mem : i∈leadSet W := mem_filter.mpr ⟨mem_univ _,x,hx,atR.symm ▸ c,zero⟩
      obtain ⟨_,y,hy,cy,nz⟩ := mem_filter.mp (same mem)
      let a := x i/y i
      let z := x-a • y
      have hz : z∈W := W.sub_mem hx (W.smul_mem a (incl hy))
      have clear : clearTo (r+1) z := by
        intro j hj
        by_cases small : idx j<r
        · have yj := cy j (small.trans_eq atR.symm)
          simp [z,c j small,yj]
        · rw [unique j (by omega)]
          change x i-(x i/y i)*y i=0
          rw [div_mul_cancel₀ _ nz,sub_self]
      have inside := ih (r+1) (by omega) z hz clear
      have both := U.add_mem inside (U.smul_mem a hy)
      simpa [z] using both
  intro x hx
  exact cancel n 0 (by omega) x hx (fun j h=>False.elim (Nat.not_lt_zero _ h))

theorem minimal_invariant {G : Type} (action : G→(I→ℂ)→ₗ[ℂ](I→ℂ)) (W : Submodule ℂ (I→ℂ))
    (nz : W≠⊥) (closed : ∀ g,∀ x∈W,action g x∈W) :
    ∃ U : Submodule ℂ (I→ℂ),U≤W ∧ U≠⊥ ∧ (∀ g,∀ x∈U,action g x∈U) ∧
      ∀ V : Submodule ℂ (I→ℂ),V≤U → (∀ g,∀ x∈V,action g x∈V) → V=⊥ ∨ V=U := by
  classical
  let P (n : ℕ) := ∃ U : Submodule ℂ (I→ℂ),U≤W ∧ U≠⊥ ∧
    (∀ g,∀ x∈U,action g x∈U) ∧ (leadSet U).card=n
  have has : ∃ n,P n := ⟨_,W,le_rfl,nz,closed,rfl⟩
  obtain ⟨U,uw,nu,stable,size⟩ := Nat.find_spec has
  refine ⟨U,uw,nu,stable,?_⟩
  intro V vu sv
  by_cases vz : V=⊥
  · exact Or.inl vz
  · right
    have least := Nat.find_min' has (show P (leadSet V).card from ⟨V,vu.trans uw,vz,sv,rfl⟩)
    have subset := leads_mono vu
    have eq := eq_of_subset_of_card_le subset (size.trans_le least)
    exact le_antisymm vu (leads_separate vu eq.ge)

end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.leads_mono
#print axioms SparseHalfSuite.Regular.leads_separate
#print axioms SparseHalfSuite.Regular.minimal_invariant
