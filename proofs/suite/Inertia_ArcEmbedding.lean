import Inertia_CycleArc
import Inertia_SplitLaw
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open Cuts
noncomputable section

def labelledEquiv {I J K T : Type} (e : I⊕J ≃ K) : (I×T)⊕(J×T) ≃ K×T where
  toFun := Sum.elim (fun a=>(e (.inl a.1),a.2)) (fun b=>(e (.inr b.1),b.2))
  invFun v := Sum.elim (fun i=>Sum.inl (i,v.2)) (fun j=>Sum.inr (j,v.2)) (e.symm v.1)
  left_inv := by rintro (⟨i,s⟩|⟨j,t⟩) <;> simp
  right_inv := by
    rintro ⟨v,t⟩
    have d := e.apply_symm_apply v
    cases h : e.symm v with
    | inl i => rw [h] at d;simp [h,d]
    | inr j => rw [h] at d;simp [h,d]

theorem push_reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (e : I ≃ J) (p : V J) :
    push e (fun i=>p (e i))=p := by
  funext j;unfold push
  change (∑ i,(fun k : J=>if k=j then p k else 0) (e i))=p j
  exact (Equiv.sum_comp e (fun k : J=>if k=j then p k else 0)).trans (by simp)

theorem reindex_centered {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω] [DecidableEq J]
    (e : I ≃ J) (A : M J) (w : V J) (π : V Ω) (f : Ω→V I)
    (law : Centered (fun i j=>A (e i) (e j)) (fun i=>w (e i)) π f) :
    Centered A w π (fun k=>push e (f k)) := by
  have result := embed_law e A _ π f law
  rwa [push_reindex] at result

theorem law_implies_beta {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] (A : M I) (w : V I)
    (π : V Ω) (f : Ω→V I) (cap : capacities w) (prob : capacities π) (law : Centered A w π f) : beta A w≤1/50 := by
  have le := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_left (beta_le (A:=A) cap (law.1 k)) (prob.1 k))
  rw [←sum_mul,prob.2,one_mul] at le;exact le.trans law.2.2

theorem normalize_mass {I : Type} [Fintype I] (p : V I) (p0 : ∀ i,0≤p i)
    {a : ℝ} (sum : (∑ i,p i)=a) (a0 : 0<a) : capacities (fun i=>p i/a) := by
  refine ⟨fun i=>div_nonneg (p0 i) a0.le,?_⟩
  simp only [div_eq_mul_inv,←sum_mul,sum,mul_inv_cancel₀ a0.ne']
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.push_reindex
#print axioms SparseHalfSuite.PentagonGluing.reindex_centered
#print axioms SparseHalfSuite.PentagonGluing.law_implies_beta
#print axioms SparseHalfSuite.PentagonGluing.normalize_mass

