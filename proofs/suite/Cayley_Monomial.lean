import Cayley_SpaceStabilizer
namespace SparseHalfSuite.Regular
noncomputable section
variable {I : Type} [Fintype I]

def MonomialVector {G : Type} [Group G] (π : LinearAction G I) (B : HermitianPairing I) (x : I→ℂ) :=
  ∀ g : G,(∃ c : ℂ,c≠0 ∧ π.op g x=c • x) ∨ B.B (π.op g x) x=0

theorem monomial_vector {G : Type} [Group G] [Fintype G] (π : LinearAction G I)
    (B : HermitianPairing I) (unitary : IsUnitary π B) (W : Submodule ℂ (I→ℂ))
    (nz : W≠⊥) (closed : Stable π W) {r : ℕ} (period : ∀ g : G,g^(2^r)=1) :
    ∃ x∈W,x≠0 ∧ MonomialVector π B x := by
  classical
  have descend (n : ℕ) : ∀ (K : Type) [Group K] [Fintype K],Fintype.card K≤n →
      ∀ (a : LinearAction K I),IsUnitary a B → ∀ V : Submodule ℂ (I→ℂ),
      V≠⊥ → Stable a V → (∀ h : K,h^(2^r)=1) → ∃ x∈V,x≠0 ∧ MonomialVector a B x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K _ _ bound a uni V nv sv exponent
      obtain ⟨U,uv,nu,su,simple⟩ := minimal_invariant a.op V nv sv
      have positive : ∃ v∈U,v≠0 := by
        by_contra! h
        apply nu;apply le_antisymm _ bot_le
        intro v hv;show v=0;exact h v hv
      by_cases all : scalars a U su=⊤
      · obtain ⟨v,hv,vn⟩ := positive
        refine ⟨v,uv hv,vn,?_⟩
        intro g
        have member : g∈scalars a U su := all ▸ Subgroup.mem_top _
        obtain ⟨c,cn,mode⟩ := member
        exact Or.inl ⟨c,cn,mode _ hv⟩
      · obtain ⟨Z,zu,inh,proper,orth⟩ := split_character_space a B uni U positive su simple exponent all
        let H := invariantSpace a Z
        letI : Fintype H := Fintype.ofFinite _
        have nonto : ¬Function.Surjective (fun h : H=>h.val) := by
          intro onto;apply proper;apply top_unique
          intro g _;obtain ⟨t,rfl⟩ := onto g;exact t.property
        have smaller : Fintype.card H<n :=
          (Fintype.card_lt_of_injective_not_surjective (fun h : H=>h.val) Subtype.val_injective nonto).trans_le bound
        let act := restrictAction a H
        have orbit : Stable act Z := fun h v hv=>(h.property v).mp hv
        have preserve : IsUnitary act B := fun h x y=>uni h.val x y
        have hz : Z≠⊥ := by
          intro empty;obtain ⟨x,hx,xn⟩ := inh;rw [empty] at hx;exact xn hx
        have ep (h : H) : h^(2^r)=1 := Subtype.ext (by simpa using exponent h.val)
        obtain ⟨x,xz,xn,mono⟩ := ih (Fintype.card H) smaller H le_rfl act preserve Z hz orbit ep
        refine ⟨x,uv (zu xz),xn,?_⟩
        intro g
        by_cases present : g∈H
        · exact mono ⟨g,present⟩
        · exact Or.inr (orth g present x xz)
  exact descend (Fintype.card G) G le_rfl π unitary W nz closed period
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.monomial_vector
