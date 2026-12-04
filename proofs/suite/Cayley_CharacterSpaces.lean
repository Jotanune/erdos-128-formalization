import Cayley_FiniteSubspace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
open Finset
namespace SparseHalfSuite.Regular
noncomputable section
variable {G I : Type} [Group G]

structure LinearAction (G I : Type) [Group G] where
  op : G→(I→ℂ)→ₗ[ℂ](I→ℂ)
  one : ∀ x,op 1 x=x
  mul : ∀ g h x,op (g*h) x=op g (op h x)

theorem half_power (π : LinearAction G I) {g : G} {n : ℕ} (W : Submodule ℂ (I→ℂ))
    (stable : ∀ x∈W,π.op (g^n) x∈W) {x : I→ℂ} (hx : x∈W) (nz : x≠0)
    {μ : ℂ} (mn : μ≠0) (mode : π.op (g^(2*n)) x=μ • x) :
    ∃ (y : I→ℂ) (z : ℂ),y∈W ∧ y≠0 ∧ z≠0 ∧ π.op (g^n) y=z • y := by
  let c := Complex.exp (Complex.log μ/2)
  have cp : c≠0 := Complex.exp_ne_zero _
  have cs : c*c=μ := by
    change Complex.exp _*Complex.exp _=μ
    rw [←Complex.exp_add,show Complex.log μ/2+Complex.log μ/2=Complex.log μ by ring,Complex.exp_log mn]
  let T := π.op (g^n)
  have square : T (T x)=μ • x := by rw [←π.mul,←pow_add,←two_mul,mode]
  let y := T x+c • x
  by_cases zero : y=0
  · refine ⟨x,-c,hx,nz,neg_ne_zero.mpr cp,?_⟩
    change T x=(-c) • x
    have e : T x= -(c • x) := eq_neg_of_add_eq_zero_left zero
    simpa using e
  · refine ⟨y,c,W.add_mem (stable x hx) (W.smul_mem c hx),zero,cp,?_⟩
    change T (T x+c • x)=c • (T x+c • x)
    rw [map_add,map_smul,square,smul_add,smul_smul,cs,add_comm]

theorem power_eigenvector (π : LinearAction G I) (g : G) (r : ℕ) (W : Submodule ℂ (I→ℂ))
    (stable : ∀ x∈W,π.op g x∈W) {x : I→ℂ} (hx : x∈W) (nz : x≠0)
    {μ : ℂ} (mn : μ≠0) (power : π.op (g^(2^r)) x=μ • x) :
    ∃ (y : I→ℂ) (z : ℂ),y∈W ∧ y≠0 ∧ z≠0 ∧ π.op g y=z • y := by
  have invariant (n : ℕ) : ∀ v∈W,π.op (g^n) v∈W := by
    induction n with
    | zero => intro v hv;simpa [π.one] using hv
    | succ k ih => intro v hv;rw [pow_succ,π.mul];exact ih _ (stable v hv)
  induction r generalizing x μ with
  | zero => exact ⟨x,μ,hx,nz,mn,by simpa using power⟩
  | succ k ih =>
    rw [pow_succ,Nat.mul_comm (2^k) 2] at power
    obtain ⟨y,z,mem,yn,zn,eig⟩ := half_power π W (invariant (2^k)) hx nz mn power
    exact ih mem yn zn eig

theorem simultaneous_characters (π : LinearAction G I) (S : Finset G) (r : ℕ)
    (exponent : ∀ g∈S,g^(2^r)=1) (commute : ∀ g∈S,∀ h∈S,g*h=h*g)
    (W : Submodule ℂ (I→ℂ)) (nz : ∃ x∈W,x≠0) (stable : ∀ g∈S,∀ x∈W,π.op g x∈W) :
    ∃ x∈W,x≠0 ∧ ∀ g∈S,∃ z : ℂ,z≠0 ∧ π.op g x=z • x := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty => obtain ⟨x,h,n⟩ := nz;exact ⟨x,h,n,by simp⟩
  | @insert g S ng ih =>
    obtain ⟨x,hx,xn⟩ := nz
    have ing : g∈insert g S := mem_insert_self _ _
    have present {j : G} (hj : j∈S) : j∈insert g S := mem_insert_of_mem hj
    have period : π.op (g^(2^r)) x=(1:ℂ) • x := by rw [exponent g ing,π.one,one_smul]
    obtain ⟨y,z,hy,yn,zn,mode⟩ := power_eigenvector π g r W (stable g ing) hx xn one_ne_zero period
    let L : (I→ℂ)→ₗ[ℂ](I→ℂ) := π.op g-z • LinearMap.id
    let U := W ⊓ LinearMap.ker L
    have member v : v∈U ↔ v∈W ∧ π.op g v=z • v := by
      change (v∈W ∧ π.op g v-z • v=0) ↔ _;rw [sub_eq_zero]
    have closed j (hj : j∈S) v (hv : v∈U) : π.op j v∈U := by
      obtain ⟨w,e⟩ := (member v).mp hv
      apply (member _).mpr
      refine ⟨stable j (present hj) v w,?_⟩
      rw [←π.mul,commute g ing j (present hj),π.mul,e,map_smul]
    obtain ⟨v,hv,vn,other⟩ := ih (fun j hj=>exponent j (present hj))
      (fun j hj k hk=>commute j (present hj) k (present hk)) U ⟨y,(member _).mpr ⟨hy,mode⟩,yn⟩ closed
    refine ⟨v,((member v).mp hv).1,vn,?_⟩
    intro j hj
    rcases mem_insert.mp hj with eq|ins
    · exact eq ▸ ⟨z,zn,((member v).mp hv).2⟩
    · exact other j ins
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.half_power
#print axioms SparseHalfSuite.Regular.power_eigenvector
#print axioms SparseHalfSuite.Regular.simultaneous_characters
