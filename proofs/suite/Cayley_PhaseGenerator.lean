import Cayley_IntegralMode
import Cayley_RationalSigns
open Finset R3Spectral
namespace SparseHalfSuite.Octagon
open Regular Induced
noncomputable section

def residue (n : ℕ) : Fin 8 := ⟨n%8,Nat.mod_lt _ (by decide)⟩

theorem vertex_power (n : ℕ) : (vertex 1)^n=vertex (residue n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [pow_succ,ih,mul_comm,←vertex_successor]
    congr 1;apply Fin.ext
    change (n%8+1)%8=(n+1)%8
    rw [Nat.mod_add_mod]

theorem primitive_power (r : Fin 8) (genuine : (vertex r)^4≠1) : (vertex r)^r.val=vertex 1 := by
  have asPower : vertex r=(vertex 1)^r.val := by
    rw [vertex_power];congr 1;apply Fin.ext;exact (Nat.mod_eq_of_lt r.isLt).symm
  have oddTable : ∀ t : Fin 8,residue (t.val*4)=0 ∨ residue (t.val*t.val)=1 := by decide
  rcases oddTable r with small|unit
  · exfalso;apply genuine;rw [asPower,←pow_mul,vertex_power,small];rfl
  · rw [asPower,←pow_mul,vertex_power,unit]

theorem genuine_phase {I : Type} [Nonempty I] (N : I→Finset I) (F : I→ℂ) {ev : ℝ}
    (mode : ∀ i,(∑ j∈N i,F j)=(ev:ℂ)*F i) (irr : ∀ q : ℚ,ev≠(q:ℝ)) :
    ∃ i,(F i)^4≠1 := by
  classical
  by_contra! h
  let z i := realSign (F i)
  have signed (i : I) := fourth_sign (Induced.fourth_values (F i) (h i))
  have eigen (i : I) : (∑ j∈N i,z j)=ev*z i := by
    have re := congrArg Complex.re (mode i)
    have im := congrArg Complex.im (mode i)
    simp [Complex.mul_re,Complex.mul_im] at re im
    unfold z realSign;rw [sum_add_distrib];linarith only [re,im]
  obtain ⟨k,integer⟩ := OddTransform.signed_integer N z signed eigen (Classical.choice ‹Nonempty I›)
  exact irr (k:ℚ) (by simpa using integer)

theorem induced_frequencies {G : Type} [Group G] [Fintype G] (H : Subgroup G) (χ : H→*ℂˣ)
    (θ : G→Fin 8) (labels : ∀ g,vertex (θ g)=(characterAction H χ).phase g (coset H 1))
    (existsPrimitive : ∃ g,((characterAction H χ).phase g (coset H 1))^4≠1) :
    ∃ m : ℕ,∀ t,(univ.filter (fun i=>θ i=t)).card=m := by
  classical
  letI : Fintype (Cosets H) := Fintype.ofFinite _
  obtain ⟨g,primitive⟩ := existsPrimitive
  let r := θ g
  let h := factor H g (coset H 1)
  have hr : (χ h:ℂ)=vertex r := (labels g).symm
  have root : (vertex r)^4≠1 := (labels g) ▸ primitive
  let l := h^r.val
  have gen : (χ l:ℂ)=vertex 1 := by
    dsimp only [l];rw [map_pow,Units.val_pow_eq_pow_val,hr,primitive_power _ root]
  obtain ⟨st,phase⟩ := character_at_origin H χ l
  exact column_fibres (characterAction H χ) (coset H 1) θ (fun q=>(labels q).symm) (l:G) st (phase.trans gen)
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.vertex_power
#print axioms SparseHalfSuite.Octagon.primitive_power
#print axioms SparseHalfSuite.Octagon.genuine_phase
#print axioms SparseHalfSuite.Octagon.induced_frequencies
