import Cayley_CharacterShore
open Finset
namespace SparseHalfSuite.Regular
noncomputable section
variable {G J : Type} [Group G]

def act (π : PhaseAction G J) (g : G) : (J→ℂ)→ₗ[ℂ](J→ℂ) where
  toFun x j := π.phase g ((π.perm g).symm j)*x ((π.perm g).symm j)
  map_add' := by intro x y;funext j;exact mul_add _ _ _
  map_smul' := by intro t x;funext j;dsimp;ring

theorem act_at (π : PhaseAction G J) (g : G) (x : J→ℂ) (i : J) :
    act π g x (π.perm g i)=π.phase g i*x i := by simp [act]

theorem act_mul (π : PhaseAction G J) (g h : G) (x : J→ℂ) :
    act π (g*h) x=act π g (act π h x) := by
  funext j
  obtain ⟨i,rfl⟩ := (π.perm (g*h)).surjective j
  rw [act_at,π.perm_mul,act_at,act_at,π.phase_mul];ring

/-- S is a union of conjugacy classes, with no choice of their enumeration. -/
def CentralSet (S : Finset G) := ∀ s g,s∈S ↔ g*s*g⁻¹∈S

theorem convolution_commutes (π : PhaseAction G J) (S : Finset G) (central : CentralSet S)
    (g : G) (x : J→ℂ) :
    (∑ s∈S,act π s (act π g x))=act π g (∑ s∈S,act π s x) := by
  classical
  rw [map_sum]
  symm
  apply sum_bij (fun s _=>g*s*g⁻¹)
  · intro s hs;exact (central s g).mp hs
  · intro i _ j _ eq
    exact mul_left_cancel (mul_right_cancel eq)
  · intro t ht
    refine ⟨g⁻¹*t*g,?_,by simp [mul_assoc]⟩
    exact (central _ g).mpr (by simpa [mul_assoc] using ht)
  · intro s _
    rw [←act_mul,←act_mul];simp [mul_assoc]

def convolution (π : PhaseAction G J) (S : Finset G) : (J→ℂ)→ₗ[ℂ](J→ℂ) := ∑ s∈S,act π s

theorem convolution_sum (π : PhaseAction G J) (S : Finset G) (x : J→ℂ) :
    convolution π S x=∑ s∈S,act π s x := by simp [convolution,LinearMap.sum_apply]

def irreducible (π : PhaseAction G J) : Prop := ∀ U : Submodule ℂ (J→ℂ),
  (∀ g,∀ x∈U,act π g x∈U) → U=⊥ ∨ U=⊤

theorem central_eigenspace (π : PhaseAction G J) (S : Finset G) (central : CentralSet S)
    (simple : irreducible π) (ev : ℂ) (w : J→ℂ) (nz : w≠0)
    (mode : convolution π S w=ev • w) : ∀ x,convolution π S x=ev • x := by
  let L : (J→ℂ)→ₗ[ℂ](J→ℂ) := convolution π S-ev • LinearMap.id
  let U := LinearMap.ker L
  have membership (x : J→ℂ) : x∈U ↔ convolution π S x=ev • x := by
    change convolution π S x-ev • x=0 ↔ _;exact sub_eq_zero
  have stable (g : G) (x : J→ℂ) (mem : x∈U) : act π g x∈U := by
    apply (membership _).mpr
    rw [convolution_sum,convolution_commutes π S central,←convolution_sum,(membership x).mp mem,map_smul]
  rcases simple U stable with trivial|whole
  · have mem := (membership w).mpr mode
    rw [trivial] at mem;exact (nz mem).elim
  · intro x;apply (membership x).mp;rw [whole];exact Submodule.mem_top

theorem central_column [DecidableEq J] (π : PhaseAction G J) (S : Finset G)
    (central : CentralSet S) (simple : irreducible π) (ev : ℂ) (w : J→ℂ) (nz : w≠0)
    (mode : convolution π S w=ev • w) (e j : J) :
    (∑ s∈S,if π.perm s e=j then π.phase s e else 0)=if j=e then ev else 0 := by
  classical
  let basis (t : J) : ℂ := if t=e then 1 else 0
  have atEntry (s : G) : act π s basis j=(if π.perm s e=j then π.phase s e else 0) := by
    obtain ⟨i,hi⟩ := (π.perm s).surjective j
    rw [←hi,act_at]
    by_cases h : i=e
    · simp [basis,h]
    · simp [basis,h,Ne.symm h]
  have eq := congrFun (central_eigenspace π S central simple ev w nz mode basis) j
  rw [convolution_sum] at eq
  simpa [sum_apply,atEntry,basis,mul_ite] using eq
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.act_at
#print axioms SparseHalfSuite.Regular.act_mul
#print axioms SparseHalfSuite.Regular.convolution_commutes
#print axioms SparseHalfSuite.Regular.convolution_sum
#print axioms SparseHalfSuite.Regular.central_eigenspace
#print axioms SparseHalfSuite.Regular.central_column
