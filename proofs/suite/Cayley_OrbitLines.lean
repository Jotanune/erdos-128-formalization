import Cayley_Monomial
import Cayley_Abelian
open Finset ComplexConjugate
namespace SparseHalfSuite.Regular
open Induced
noncomputable section
variable {G I : Type} [Group G]

def lineStabilizer (π : LinearAction G I) (x : I→ℂ) : Subgroup G where
  carrier := {g | ∃ c : ℂ,c≠0 ∧ π.op g x=c • x}
  one_mem' := ⟨1,one_ne_zero,by rw [π.one,one_smul]⟩
  mul_mem' := by
    rintro g h ⟨a,an,L⟩ ⟨b,bn,R⟩
    exact ⟨b*a,mul_ne_zero bn an,by rw [π.mul,R,map_smul,L,smul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,an,L⟩
    refine ⟨a⁻¹,inv_ne_zero an,action_inj π g ?_⟩
    rw [undo,map_smul,L,smul_smul,inv_mul_cancel₀ an,one_smul]

theorem line_character (π : LinearAction G I) (x : I→ℂ) (xn : x≠0) :
    ∃ χ : lineStabilizer π x→*ℂˣ,∀ h,π.op h.val x=(χ h:ℂ) • x := by
  let H := lineStabilizer π x
  obtain ⟨c,nz,action⟩ := character_on_line (restrictAction π H) xn (fun h=>h.property)
  let χ : H→*ℂˣ := {
    toFun := fun h=> Units.mk0 (c h) (nz h)
    map_one' := Units.ext (by exact c.map_one)
    map_mul' := fun a b=>Units.ext (by exact c.map_mul a b) }
  exact ⟨χ,action⟩

def orbitLine (π : LinearAction G I) (x : I→ℂ) (j : Cosets (lineStabilizer π x)) :=
  π.op (representative _ j) x

theorem origin_line (π : LinearAction G I) (x : I→ℂ) :
    orbitLine π x (coset _ 1)=x := by rw [orbitLine,rep_one,π.one]

theorem orbit_orthogonal (π : LinearAction G I) (B : HermitianPairing I) (unitary : IsUnitary π B)
    {x : I→ℂ} (mono : MonomialVector π B x) {i j : Cosets (lineStabilizer π x)} (ne : i≠j) :
    B.B (orbitLine π x i) (orbitLine π x j)=0 := by
  let H := lineStabilizer π x
  let a := representative H i
  let b := representative H j
  have off : b⁻¹*a∉H := by
    intro mem
    have e := (coset_eq H b a).mpr mem
    change coset H (representative H j)=coset H (representative H i) at e
    rw [rep_mk,rep_mk] at e;exact ne.symm e
  have orth := (mono (b⁻¹*a)).resolve_left off
  have expr := unitary b (π.op (b⁻¹*a) x) x
  rw [←π.mul,show b*(b⁻¹*a)=a by simp] at expr
  exact expr.trans orth

theorem orbit_permute (π : LinearAction G I) (x : I→ℂ) {χ : lineStabilizer π x→*ℂˣ}
    (mode : ∀ h,π.op h.val x=(χ h:ℂ) • x) (g : G) (j : Cosets (lineStabilizer π x)) :
    π.op g (orbitLine π x j)=(characterAction _ χ).phase g j • orbitLine π x (shift _ g j) := by
  let H := lineStabilizer π x
  let s := representative H (shift H g j)
  let h := factor H g j
  have eq : g*representative H j=s*h.val := by simp [s,h,factor]
  change π.op g (π.op (representative H j) x)=(χ h:ℂ) • π.op s x
  rw [←π.mul,eq,π.mul,mode,map_smul]

theorem pairing_sum {J : Type} (B : HermitianPairing I) (S : Finset J) (f : J→I→ℂ) (y : I→ℂ) :
    B.B (∑ j∈S,f j) y=∑ j∈S,B.B (f j) y := by
  classical
  have z : B.B 0 y=0 := by
    have h := B.add 0 0 y;simp only [zero_add] at h;linear_combination -h
  induction S using Finset.induction_on with
  | empty => simpa using z
  | @insert j S nj ih => rw [sum_insert nj,sum_insert nj,B.add,ih]

theorem pairing_scale (B : HermitianPairing I) (c : ℂ) (x y : I→ℂ) :
    B.B (c • x) y=c*B.B x y := by simpa using B.scale c 1 x y
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.line_character
#print axioms SparseHalfSuite.Regular.origin_line
#print axioms SparseHalfSuite.Regular.orbit_orthogonal
#print axioms SparseHalfSuite.Regular.orbit_permute
#print axioms SparseHalfSuite.Regular.pairing_sum
#print axioms SparseHalfSuite.Regular.pairing_scale
