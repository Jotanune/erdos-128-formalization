import Cayley_DyadicAutomorphism
import Cayley_RationalSigns
import Cayley_Theorem
open Finset R3Spectral
namespace SparseHalfSuite.Regular
open Dyadic Induced OddTransform
noncomputable section

theorem powered_mode {I : Type} (N : I→Finset I) (F : I→ℂ) (q : ℚ) (k : ℕ)
    (period : ∀ i,F i^(2*2^k)=1) (mode : ∀ i,(∑ a∈N i,F a)=(q:ℂ)*F i) (j : ℕ) :
    ∀ i,(∑ a∈N i,F a^(2*j+1))=(q:ℂ)*F i^(2*j+1) := by
  obtain ⟨z,root⟩ := primitive_exists k
  choose n hn using fun i=>phase_power root (F i) (period i)
  let K := cyclo z
  let f (i : I) : K := (⟨z,generator_mem z⟩:K)^(n i)
  let inc := K.subtype
  have values i : inc (f i)=F i := (hn i).symm
  have eq i : (∑ a∈N i,f a)=(q:K)*f i := by
    apply Subtype.ext
    change inc (∑ a∈N i,f a)=inc ((q:K)*f i)
    simpa only [map_sum,map_mul,map_ratCast,values] using mode i
  obtain ⟨σ,act⟩ := odd_automorphism root j
  let η := inc.comp σ.toRingHom
  have action i : η (f i)=F i^(2*j+1) := (act (n i)).trans (by rw [hn i])
  intro i
  simpa only [map_sum,map_mul,map_ratCast,action] using congrArg η (eq i)

theorem rational_criterion {G : Type} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (non : S.Nonempty) (simple : 1∉S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S)
    (central : CentralSet S) {k : ℕ} (size : Fintype.card G=2^k) {ev : ℝ}
    (ps : PSD (diagShift (cayley S) (fun _=>ev)))
    (eig : ∃ f : V G,f≠0 ∧ ∀ g,row (cayley S) f g=ev*f g) :
    beta (cayley S) (uniform G)=((S.card:ℝ)+ev)/(8*orderR G) ↔ ∃ q : ℚ,ev=(q:ℝ) := by
  classical
  obtain ⟨s,edge⟩ := non
  have ne : (1:G)≠s := fun h=>simple (h ▸ edge)
  have diag (i : G) : cayley S i i=0 := by simp [cayley,simple]
  have sym := cayley_symm S inverse
  have neg := edge_test (cayley S) sym ne (diag _) (diag _)
    (show cayley S 1 s=1 by simp [cayley,edge]) ps
  have degree i : row (cayley S) (fun _=>1) i=(S.card:ℝ) := by simp [cayley_rows]
  have criterion := (bisection sym (Nat.cast_nonneg _) (show ev<0 by linarith) degree ps).2
  have rows (f : V G) i : row (cayley S) f i=(∑ a∈neighbors S i,f a) :=
    (cayley_rows S f i).trans (sum_neighbors S i f).symm
  constructor
  · intro equality
    obtain ⟨y,sign,mode⟩ := criterion.mp equality
    obtain ⟨t,et⟩ := signed_integer (neighbors S) y sign (fun i=>(rows y i).symm.trans (mode i)) 1
    exact ⟨t,by simpa using et⟩
  · rintro ⟨q,rfl⟩
    have period (g : G) : g^(2^k)=1 := by rw [←size];exact pow_card_eq_one
    obtain ⟨H,χ,sc⟩ := least_character (cayley S) S (cayley_rows S) central inverse period eig
    let F := column H χ
    have smaller i : F i^(2^k)=1 := phase_order H χ _ period i _
    have roots i : F i^(2*2^k)=1 := by rw [Nat.mul_comm,pow_mul,smaller,one_pow]
    have eq i : (∑ a∈neighbors S i,F a)=(q:ℂ)*F i := by simpa [F] using character_equation H χ S sc i
    have mode := real_signed_from_modes (neighbors S) F q (2^k) (by positivity) roots
      (fun j _=>powered_mode (neighbors S) F q k roots eq j)
    apply criterion.mpr
    refine ⟨fun i=>orient (F i),fun i=>?_,fun i=>(rows _ _).trans (mode i)⟩
    by_cases side : positivePhase (F i) <;> simp [orient,side]
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.powered_mode
#print axioms SparseHalfSuite.Regular.rational_criterion
