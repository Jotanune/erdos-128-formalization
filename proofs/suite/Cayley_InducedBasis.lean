import Cayley_OrbitLines
open Finset
namespace SparseHalfSuite.Regular
open Induced
noncomputable section
variable {G I : Type} [Group G]

def synthesis {J : Type} [Fintype J] (v : J→I→ℂ) : (J→ℂ)→ₗ[ℂ](I→ℂ) where
  toFun c := ∑ j,c j • v j
  map_add' := by intro c d;simp [add_smul,sum_add_distrib]
  map_smul' := by intro a c;simp [Finset.smul_sum,smul_smul]

theorem coefficient {J : Type} [Fintype J] (B : HermitianPairing I) (v : J→I→ℂ)
    (orth : ∀ i j,i≠j → B.B (v i) (v j)=0) (c : J→ℂ) (j : J) :
    B.B (synthesis v c) (v j)=c j*B.B (v j) (v j) := by
  classical
  rw [show synthesis v c=∑ i,c i • v i from rfl,pairing_sum]
  simp_rw [pairing_scale]
  rw [sum_eq_single j]
  · intro i _ ne;rw [orth i j ne,mul_zero]
  · simp

theorem induced_intertwines [Fintype G] (π : LinearAction G I) {x : I→ℂ}
    {χ : lineStabilizer π x→*ℂˣ} (line : ∀ h,π.op h.val x=(χ h:ℂ) • x)
    [Fintype (Cosets (lineStabilizer π x))] (g : G) (c : Cosets (lineStabilizer π x)→ℂ) :
    π.op g (synthesis (orbitLine π x) c)=synthesis (orbitLine π x) (act (characterAction _ χ) g c) := by
  classical
  let T := characterAction _ χ
  let e := T.perm g
  let v := orbitLine π x
  change π.op g (∑ j,c j • v j)=∑ j,act T g c j • v j
  rw [map_sum,←Equiv.sum_comp e (fun j=>act T g c j • v j)]
  apply sum_congr rfl;intro j _
  rw [map_smul,act_at]
  change c j • π.op g (orbitLine π x j)=(T.phase g j*c j) • orbitLine π x (shift _ g j)
  rw [orbit_permute π x line,smul_smul,mul_comm]

theorem monomial_basis [Fintype G] [Fintype I] (π : LinearAction G I) (W : Submodule ℂ (I→ℂ))
    (nz : W≠⊥) (closed : Stable π W)
    (simple : ∀ V : Submodule ℂ (I→ℂ),V≤W → Stable π V → V=⊥ ∨ V=W)
    {r : ℕ} (period : ∀ g : G,g^(2^r)=1) :
    ∃ (H : Subgroup G) (χ : H→*ℂˣ) (F : (Cosets H→ℂ)→ₗ[ℂ](I→ℂ)),
      Function.Injective F ∧ LinearMap.range F=W ∧
      ∀ g c,π.op g (F c)=F (act (characterAction H χ) g c) := by
  classical
  let B := unitaryPairing π
  have invariant := averaging_invariant π
  obtain ⟨x,hx,xn,mono⟩ := monomial_vector π B invariant W nz closed period
  let H := lineStabilizer π x
  letI : Fintype (Cosets H) := Fintype.ofFinite _
  obtain ⟨χ,line⟩ := line_character π x xn
  let v := orbitLine π x
  let F := synthesis v
  have non j : v j≠0 := by
    intro z;apply xn;apply action_inj π (representative H j)
    exact z.trans (map_zero _).symm
  have orth i j (ne : i≠j) := orbit_orthogonal π B invariant mono ne
  have inj : Function.Injective F := by
    intro c d eq;funext j
    have e := congrArg (fun z=>B.B z (v j)) eq
    change B.B (synthesis v c) (v j)=B.B (synthesis v d) (v j) at e
    rw [coefficient B v orth,coefficient B v orth] at e
    exact mul_right_cancel₀ (B.definite _ (non j)) e
  have actF := induced_intertwines π line
  have sub : LinearMap.range F≤W := by
    rintro z ⟨c,rfl⟩
    exact W.sum_mem (fun j _=>W.smul_mem _ (closed _ _ hx))
  have stable : Stable π (LinearMap.range F) := by
    rintro g z ⟨c,rfl⟩
    exact ⟨_,(actF g c).symm⟩
  have origin : F (fun i=>if i=coset H 1 then 1 else 0)=x := by
    change (∑ i : Cosets H,(if i=coset H 1 then (1:ℂ) else 0) • v i)=x
    simpa [ite_smul] using (origin_line π x)
  have nonRange : LinearMap.range F≠⊥ := by
    intro bot
    have inRange : x∈LinearMap.range F := ⟨_,origin⟩
    rw [bot] at inRange;exact xn inRange
  exact ⟨H,χ,F,inj,(simple _ sub stable).resolve_left nonRange,actF⟩
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.coefficient
#print axioms SparseHalfSuite.Regular.induced_intertwines
#print axioms SparseHalfSuite.Regular.monomial_basis
