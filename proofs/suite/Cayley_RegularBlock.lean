import Cayley_FiniteSubspace
open Finset R3Spectral
namespace SparseHalfSuite.Regular
noncomputable section
variable {G : Type} [Group G]

def translate (g : G) : (G→ℂ)→ₗ[ℂ](G→ℂ) where
  toFun x t := x (g⁻¹*t)
  map_add' := by intro x y;rfl
  map_smul' := by intro a x;rfl

theorem translate_mul (g h : G) (x : G→ℂ) :
    translate (g*h) x=translate g (translate h x) := by
  funext t;simp [translate,mul_assoc]

def rightSum (S : Finset G) : (G→ℂ)→ₗ[ℂ](G→ℂ) where
  toFun x := fun t=>∑ s∈S,x (t*s)
  map_add' := by intro x y;funext t;simp [sum_add_distrib]
  map_smul' := by intro a x;funext t;simp [mul_sum]

theorem right_translate (S : Finset G) (g : G) (x : G→ℂ) :
    rightSum S (translate g x)=translate g (rightSum S x) := by
  funext t;simp [rightSum,translate,mul_assoc]

theorem central_regular (S : Finset G) (central : CentralSet S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S)
    (x : G→ℂ) : (∑ s∈S,translate s x)=rightSum S x := by
  classical
  funext t
  change (∑ s∈S,translate s x) t=∑ s∈S,x (t*s)
  rw [sum_apply]
  apply sum_bij (fun s _=>t⁻¹*s⁻¹*t)
  · intro s hs
    simpa using (central s⁻¹ t⁻¹).mp ((inverse s).mp hs)
  · intro s _ v _ h
    exact inv_injective (mul_left_cancel (mul_right_cancel h))
  · intro s hs
    refine ⟨t*s⁻¹*t⁻¹,(central _ _).mp ((inverse s).mp hs),?_⟩
    simp [mul_assoc]
  · intro s _;simp [translate,mul_assoc]

variable [Fintype G]

theorem least_regular_block (A : M G) (S : Finset G)
    (rows : ∀ f : V G,∀ g,row A f g=∑ s∈S,f (g*s))
    (central : CentralSet S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S)
    {ev : ℝ} (eig : ∃ f : V G,f≠0 ∧ ∀ g,row A f g=ev*f g) :
    ∃ U : Submodule ℂ (G→ℂ),U≠⊥ ∧ (∀ g,∀ x∈U,translate g x∈U) ∧
      (∀ x∈U,(∑ s∈S,translate s x)=(ev:ℂ) • x) ∧
      (∀ V : Submodule ℂ (G→ℂ),V≤U → (∀ g,∀ x∈V,translate g x∈V) → V=⊥ ∨ V=U) := by
  classical
  let L : (G→ℂ)→ₗ[ℂ](G→ℂ) := rightSum S-(ev:ℂ) • LinearMap.id
  let W := LinearMap.ker L
  have membership (x : G→ℂ) : x∈W ↔ rightSum S x=(ev:ℂ) • x := by
    change rightSum S x-(ev:ℂ) • x=0 ↔ _;exact sub_eq_zero
  have stable g x (hx : x∈W) : translate g x∈W := by
    apply (membership _).mpr;rw [right_translate,(membership _).mp hx,map_smul]
  obtain ⟨f,nf,ray⟩ := eig
  let z (g : G) := (f g:ℂ)
  have inz : z∈W := by
    apply (membership _).mpr
    funext g
    have e := (rows f g).symm.trans (ray g)
    change (∑ s∈S,(f (g*s):ℂ))=(ev:ℂ)*(f g:ℂ)
    exact_mod_cast e
  have nz : W≠⊥ := by
    intro triv
    rw [triv] at inz
    change z=0 at inz
    apply nf;funext g
    have h := congrFun inz g
    change (f g:ℂ)=0 at h
    exact_mod_cast h
  obtain ⟨U,uw,non,closed,simple⟩ := minimal_invariant translate W nz stable
  exact ⟨U,non,closed,fun x hx=>(central_regular S central inverse x).trans ((membership x).mp (uw hx)),simple⟩
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.translate_mul
#print axioms SparseHalfSuite.Regular.right_translate
#print axioms SparseHalfSuite.Regular.central_regular
#print axioms SparseHalfSuite.Regular.least_regular_block
