import Cayley_ProjectiveCenter
import Cayley_Unitary
namespace SparseHalfSuite.Regular
noncomputable section
variable {G I : Type} [Group G]

def invariantSpace (π : LinearAction G I) (U : Submodule ℂ (I→ℂ)) : Subgroup G where
  carrier := {g | ∀ x,x∈U ↔ π.op g x∈U}
  one_mem' := fun x=>by rw [π.one]
  mul_mem' := by
    intro g h hg hh x
    rw [π.mul];exact (hh x).trans (hg _)
  inv_mem' := by
    intro g hg x
    have e := hg (π.op g⁻¹ x)
    change π.op g⁻¹ x∈U ↔ π.op g (π.op g⁻¹ x)∈U at e
    rw [undo] at e;exact e.symm

def restrictAction (π : LinearAction G I) (H : Subgroup G) : LinearAction H I :=
  ⟨fun h=>π.op h.val,π.one,fun g h x=>π.mul g.val h.val x⟩

theorem action_inj (π : LinearAction G I) (g : G) : Function.Injective (π.op g) := by
  intro x y eq
  have t := congrArg (π.op g⁻¹) eq
  simpa only [←π.mul,inv_mul_cancel,π.one] using t

theorem split_character_space [Fintype G] (π : LinearAction G I) (B : HermitianPairing I)
    (unitary : IsUnitary π B) (U : Submodule ℂ (I→ℂ)) (nz : ∃ x∈U,x≠0)
    (stable : Stable π U) (simple : ∀ V : Submodule ℂ (I→ℂ),V≤U → Stable π V → V=⊥ ∨ V=U)
    {r : ℕ} (period : ∀ g : G,g^(2^r)=1) (non : scalars π U stable≠⊤) :
    ∃ V : Submodule ℂ (I→ℂ),V≤U ∧ (∃ v∈V,v≠0) ∧ invariantSpace π V≠⊤ ∧
      ∀ h∉invariantSpace π V,∀ x∈V,B.B (π.op h x) x=0 := by
  classical
  obtain ⟨g,ns,commute⟩ := projective_center π U stable period non
  obtain ⟨u,mem,un⟩ := nz
  have pwr : π.op (g^(2^r)) u=(1:ℂ) • u := by rw [period,π.one,one_smul]
  obtain ⟨y,z,hy,yn,zn,eig⟩ := power_eigenvector π g r U (stable g) mem un one_ne_zero pwr
  have norm := unit_eigenvalue π B unitary yn eig
  let L : (I→ℂ)→ₗ[ℂ](I→ℂ) := π.op g-z • LinearMap.id
  let V := U ⊓ LinearMap.ker L
  have inside x : x∈V ↔ x∈U ∧ π.op g x=z • x := by
    change (x∈U ∧ π.op g x-z • x=0) ↔ _;rw [sub_eq_zero]
  have sub : V≤U := fun x hx=>((inside x).mp hx).1
  have yv := (inside _).mpr ⟨hy,eig⟩
  have proper : invariantSpace π V≠⊤ := by
    intro all
    have closed : Stable π V := by
      intro h x hx
      have hh : h∈invariantSpace π V := all ▸ Subgroup.mem_top _
      exact (hh x).mp hx
    rcases simple V sub closed with trivial|whole
    · rw [trivial] at yv;exact yn yv
    · exact ns ⟨z,zn,fun x hx=>((inside x).mp (whole ▸ hx)).2⟩
  refine ⟨V,sub,⟨y,yv,yn⟩,proper,?_⟩
  intro h notStable x hx
  obtain ⟨a,_,comm⟩ := commute h
  have distinct : a≠1 := by
    rintro rfl
    apply notStable
    intro v
    have unit : ∀ w∈U,π.op g (π.op h w)=π.op h (π.op g w) := by simpa using comm
    constructor
    · intro hv
      obtain ⟨vu,ev⟩ := (inside v).mp hv
      exact (inside _).mpr ⟨stable _ _ vu,by rw [unit v vu,ev,map_smul]⟩
    · intro hv
      obtain ⟨hu,hev⟩ := (inside _).mp hv
      have vu := stable h⁻¹ _ hu
      rw [←π.mul,inv_mul_cancel,π.one] at vu
      apply (inside _).mpr;refine ⟨vu,action_inj π h ?_⟩
      rw [←unit v vu,hev,map_smul]
  obtain ⟨xu,xe⟩ := (inside _).mp hx
  exact separate_characters π B unitary norm distinct (by rw [comm x xu,xe,map_smul,smul_smul]) xe
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.action_inj
#print axioms SparseHalfSuite.Regular.split_character_space
