import Cayley_ExponentOrder
import Mathlib.GroupTheory.QuotientGroup.Defs
namespace SparseHalfSuite.Regular
noncomputable section
variable {G I : Type} [Group G]

def Stable (π : LinearAction G I) (W : Submodule ℂ (I→ℂ)) := ∀ g,∀ x∈W,π.op g x∈W

theorem undo (π : LinearAction G I) (g : G) (x : I→ℂ) : π.op g (π.op g⁻¹ x)=x := by
  rw [←π.mul,mul_inv_cancel,π.one]

def scalars (π : LinearAction G I) (W : Submodule ℂ (I→ℂ)) (stable : Stable π W) : Subgroup G where
  carrier := {g | ∃ a : ℂ,a≠0 ∧ ∀ x∈W,π.op g x=a • x}
  one_mem' := ⟨1,one_ne_zero,fun x _=>by rw [π.one,one_smul]⟩
  mul_mem' := by
    rintro g h ⟨a,an,L⟩ ⟨b,bn,R⟩
    exact ⟨b*a,mul_ne_zero bn an,fun x hx=>by rw [π.mul,R x hx,map_smul,L x hx,smul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,an,L⟩;refine ⟨a⁻¹,inv_ne_zero an,?_⟩
    intro x hx
    have e := L (π.op g⁻¹ x) (stable _ _ hx)
    rw [undo] at e
    simpa [smul_smul,an] using (congrArg (fun y : I→ℂ=>a⁻¹ • y) e).symm

theorem scalars_normal (π : LinearAction G I) (W : Submodule ℂ (I→ℂ)) (stable : Stable π W) :
    (scalars π W stable).Normal := by
  constructor
  rintro h ⟨a,an,L⟩ g
  refine ⟨a,an,?_⟩
  intro x hx
  rw [π.mul,π.mul,L _ (stable _ _ hx),map_smul,undo]

theorem projective_center [Fintype G] (π : LinearAction G I) (W : Submodule ℂ (I→ℂ))
    (stable : Stable π W) {r : ℕ} (period : ∀ g : G,g^(2^r)=1)
    (nonscalar : scalars π W stable≠⊤) :
    ∃ g : G,g∉scalars π W stable ∧ ∀ h : G,∃ a : ℂ,a≠0 ∧
      ∀ x∈W,π.op g (π.op h x)=a • π.op h (π.op g x) := by
  classical
  let H := scalars π W stable
  letI : H.Normal := scalars_normal π W stable
  let Q := G ⧸ H
  let φ := QuotientGroup.mk' H
  letI : Fintype Q := Fintype.ofFinite _
  have ep (q : Q) : q^(2^r)=1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H q
    rw [←map_pow,period,map_one]
  obtain ⟨n,order⟩ := two_power_size ep
  have elem : ∃ t : G,t∉H := by
    by_contra! h
    apply nonscalar;apply top_unique;intro g _;exact h g
  obtain ⟨t,out⟩ := elem
  have nz : φ t≠1 := fun e=>out ((QuotientGroup.eq_one_iff t).mp e)
  letI : Nontrivial Q := ⟨1,φ t,nz.symm⟩
  obtain ⟨q,qn,central⟩ := center_witness order Fintype.one_lt_card
  obtain ⟨g,eq⟩ := QuotientGroup.mk'_surjective H q
  change φ g=q at eq
  refine ⟨g,fun h=>qn (eq.symm.trans ((QuotientGroup.eq_one_iff g).mpr h)),?_⟩
  intro h
  let d := (g*h)*(h*g)⁻¹
  have mem : d∈H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change φ ((g*h)*(h*g)⁻¹)=1
    rw [map_mul,map_inv,map_mul,map_mul,eq,central,mul_inv_cancel]
  obtain ⟨a,an,L⟩ := mem
  refine ⟨a,an,?_⟩
  intro x hx
  have e := L (π.op (h*g) x) (stable _ _ hx)
  rw [←π.mul,show d*(h*g)=g*h by simp [d,mul_assoc],π.mul,π.mul] at e;exact e

end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.undo
#print axioms SparseHalfSuite.Regular.scalars_normal
#print axioms SparseHalfSuite.Regular.projective_center
