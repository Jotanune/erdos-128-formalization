import Cayley_Abelian
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
open Finset MulAction
namespace SparseHalfSuite.Regular
noncomputable section

theorem second_fixed_point {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {p r : ℕ} (prime : Nat.Prime p) (order : Fintype.card G=p^r) (divides : p∣Fintype.card X)
    (a : X) (fixed : ∀ g : G,g • a=a) :
    ∃ b : X,b≠a ∧ ∀ g : G,g • b=b := by
  classical
  let Q := Quotient (orbitRel G X)
  let proj (x : X) : Q := Quotient.mk'' x
  let d (q : Q) := Fintype.card {x : X // proj x=q}
  have localCard (x : X) : d (proj x)=Fintype.card (orbit G x) := by
    change Fintype.card {y : X // (Quotient.mk'' y : Quotient (orbitRel G X))=Quotient.mk'' x}=_
    simp only [Quotient.eq''];congr
  have total : Fintype.card X=∑ q : Q,d q := by
    rw [←Fintype.card_sigma];exact Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm
  have unit : d (proj a)=1 := (localCard a).trans (mem_fixedPoints_iff_card_orbit_eq_one.mp fixed)
  by_contra! no
  have factors (q : Q) (other : q≠proj a) : p∣d q := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    change p∣d (proj x)
    have non : x≠a := fun eq=>other (congrArg proj eq)
    have notOne : Fintype.card (orbit G x)≠1 := by
      intro one
      have all := mem_fixedPoints.mp (mem_fixedPoints_iff_card_orbit_eq_one.mpr one)
      obtain ⟨g,bad⟩ := no x non
      exact bad (all g)
    have mul := card_orbit_mul_card_stabilizer_eq_card_group G x
    have div : Fintype.card (orbit G x)∣p^r := ⟨_,order.symm.trans mul.symm⟩
    obtain ⟨k,_,ck⟩ := (Nat.dvd_prime_pow prime).mp div
    rw [localCard,ck]
    cases k with
    | zero => exact (notOne ck).elim
    | succ k => rw [pow_succ];exact dvd_mul_left _ _
  have split := add_sum_erase (univ : Finset Q) d (mem_univ (proj a))
  have rest : p∣∑ q∈univ.erase (proj a),d q := dvd_sum (fun q h=>factors q (mem_erase.mp h).1)
  rw [←total,unit] at split
  rw [←split] at divides
  have imp : p∣1 := (Nat.dvd_add_iff_left rest).mpr divides
  exact prime.not_dvd_one imp

theorem center_witness {G : Type} [Group G] [Fintype G] {r : ℕ}
    (order : Fintype.card G=2^r) (non : 1<Fintype.card G) :
    ∃ g : G,g≠1 ∧ ∀ h : G,h*g=g*h := by
  classical
  have rpos : r≠0 := by intro z;simp [order,z] at non
  have dv : 2∣Fintype.card G := by
    rw [order];cases r with
    | zero => contradiction
    | succ r => rw [pow_succ];exact dvd_mul_left _ _
  have ord : Fintype.card (ConjAct G)=2^r :=
    (Fintype.card_congr ConjAct.toConjAct.toEquiv).symm.trans order
  obtain ⟨x,nz,cent⟩ := second_fixed_point (G:=ConjAct G) Nat.prime_two ord dv (1:G) (fun g=>by simp)
  refine ⟨x,nz,?_⟩
  intro g
  have h := cent (ConjAct.toConjAct g)
  change g*x*g⁻¹=x at h
  have e := congrArg (fun z=>z*g) h
  simpa [mul_assoc] using e

end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.second_fixed_point
#print axioms SparseHalfSuite.Regular.center_witness
