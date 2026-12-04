import Inertia_CycleCutLaw
import Inertia_CycleEnds
import Inertia_CycleCuts
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open PentagonForest Cuts
noncomputable section

def CycleLaw {n : ℕ} (p : V (Fin n)) (E : (Fin n×Fin 5)→(Fin n×Fin 5)→Bool) : Prop :=
  ∃ g : Draw×Draw→V (Fin n×Fin 5),
    Centered (binaryGraph E) (fun z=>p z.1/5) (productLaw uniformTen uniformTen) g ∧
    beta (binaryGraph E) (fun z=>p z.1/5)≤1/50

theorem long_cycle_law {n : ℕ} [NeZero n] (size : 6≤n) (p : V (Fin n)) (hp : capacities p)
    (pos : ∀ i,0<p i) (E : (Fin n×Fin 5)→(Fin n×Fin 5)→Bool) (cy : CycleGraph E) : CycleLaw p E := by
  obtain ⟨k,eq⟩ : ∃ k,n=1+(k+1) := ⟨n-2,by omega⟩
  subst n
  let next := Equiv.addRight (1 : Fin (1+(k+1)))
  obtain ⟨i,cheap⟩ := long_cycle_cut p hp.2 next (by simpa using size)
  have bound : p (i-1)+p (i+1)≤2/5*(1-p i) := by simpa [next,sub_eq_add_neg] using cheap
  exact arc_halves (by decide : 0<1) (Nat.zero_lt_succ k) i p hp pos E cy
      (single_budget (Nat.zero_lt_succ k) p hp i bound)

theorem pentagon_cycle_law (p : V (Fin 5)) (hp : capacities p) (pos : ∀ i,0<p i)
    (E : (Fin 5×Fin 5)→(Fin 5×Fin 5)→Bool) (cy : CycleGraph E) : CycleLaw p E := by
  have full : mass p=1 := by simpa [mass,Fin.sum_univ_succ,add_assoc] using hp.2
  rcases pentagon_cut full with ⟨r,single⟩|⟨r,pair⟩
  · exact arc_halves (by decide : 0<1) (by decide : 0<4) r p hp pos E cy (single_budget (by decide : 0<4) p hp r single)
  · apply arc_halves (by decide : 0<2) (by decide : 0<3) r p hp pos E cy
    have r0 : leftSite (k:=3) r (firstOf (by decide : 0<2))=r := (ends (by decide : 0<2) (by decide : 0<3) r).1
    have r1 : leftSite (k:=3) r (lastOf (by decide : 0<2))=r+1 := rfl
    have r2 : rightSite (n:=2) r (firstOf (by decide : 0<3))=r+2 := rfl
    have r4 : rightSite (n:=2) r (lastOf (by decide : 0<3))=r-1 := by
      change r+4=r-1;exact (by decide : ∀ s : Fin 5,s+4=s-1) r
    have a : (∑ i : Fin 2,p (leftSite (k:=3) r i))=side p r := by
      rw [Fin.sum_univ_two];change p (leftSite (k:=3) r (firstOf (by decide : 0<2)))+p (leftSite (k:=3) r (lastOf (by decide : 0<2)))=_
      rw [r0,r1];rfl
    have b := total_arcs (n:=2) (k:=3) p hp r
    rw [a] at b
    change p (leftSite (n:=2) (k:=3) r (lastOf _))*p (rightSite (n:=2) (k:=3) r (firstOf _))+p (leftSite (n:=2) (k:=3) r (firstOf _))*p (rightSite (n:=2) (k:=3) r (lastOf _))≤_
    rw [r1,r2,r0,r4,a,show (∑ j : Fin 3,p (rightSite (n:=2) r j))=1-side p r by linarith only [b]]
    unfold cross at pair;linarith only [pair]

end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.long_cycle_law
#print axioms SparseHalfSuite.PentagonGluing.pentagon_cycle_law

