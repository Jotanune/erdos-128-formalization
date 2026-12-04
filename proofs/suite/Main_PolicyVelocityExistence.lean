import Main_PolicyLiftVelocity
import Main_PolicyTerminalPhysical
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def pairArray (n : ℕ) := makeV n fun i=>if i==0 then one else if i==1 then one.neg else z
def pairMotion (n : ℕ) (i : Fin n) : ℝ := if i.val=0 then 1 else if i.val=1 then -1 else 0

theorem pair_direction {n : ℕ} (size : 2≤n) :
    VecTruth (pairArray n) (pairMotion n) ∧ (∑ i,pairMotion n i)=0 := by
  constructor
  · refine ⟨by simp [pairArray,makeV],?_⟩
    intro i;unfold pairArray pairMotion;rw [make_coord _ _ _ i.isLt]
    by_cases zero : i.val=0
    · simpa [zero,one] using whole 1
    · by_cases first : i.val=1
      · simpa [zero,first,one] using negated (whole 1)
      · simpa [zero,first,z] using whole 0
  · let a : Fin n:=⟨0,by omega⟩
    let b : Fin n:=⟨1,by omega⟩
    have eq (i : Fin n) : pairMotion n i=(if i=a then 1 else 0)-(if i=b then 1 else 0) := by
      by_cases zero : i.val=0 <;> by_cases first : i.val=1 <;> simp_all [pairMotion,Fin.ext_iff,a,b]
    simp only [eq,sum_sub_distrib];simp

theorem velocity_exists (g : Graph) (s : State) (m : ℕ) (p : Proposal) (out : Vec×Bool)
    (x : ℕ→ℝ) (truth : FaceState g s x) (good : g.valid=true) (ok : direction g s m p=some out) :
    ∃ h : V (Fin s.active.size),VecTruth out.1 h ∧ (∑ i,h i)=0 := by
  let U:=s.active
  have lm (i : Fin U.size) : U[i.val]!∈s.active.toList := by
    rw [getElem!_pos U i.val i.isLt];exact List.getElem_mem (l:=U.toList) (by exact i.isLt)
  have valid (i : Fin U.size) := truth.indices _ (lm i)
  obtain ⟨sz,_,_,cases'⟩:=accepted_direction g s m p out ok
  have pair:=pair_direction sz
  rcases cases' with ⟨_,eq⟩|⟨_,two,_,eq⟩|⟨flat,more,_,_⟩
  · rw [eq];exact ⟨_,pair⟩
  · rw [eq]
    have same : pairArray s.active.size=#[one,one.neg] := by rw [two];decide +kernel
    exact ⟨_,same ▸ pair.1,pair.2⟩
  · by_cases full : m=4
    · subst m
      obtain ⟨e,lam,b,_,_,_,_,_,enc⟩:=accepted_full_mode g s p out good valid flat ok
      have total : (∑ i,realWeights g U i)≠0 := by
        have positive k : 0<realWeights g U k := by
          unfold realWeights
          rw [getElem!_pos g.units _ (valid k)]
          obtain ⟨gt,positive,_,_⟩:=valid_full_graph g good
          apply div_pos (by exact_mod_cast positive ⟨_,valid k⟩) (by exact_mod_cast Nat.pos_of_ne_zero gt)
        let first : Fin U.size:=⟨0,by change 0<s.active.size;omega⟩
        exact (sum_pos' (fun k _=>(positive k).le) ⟨first,mem_univ _,positive first⟩).ne'
      exact ⟨_,enc,full_tangent (realWeights g U) (fun i=>b*e i) total⟩
    · have large:=more.resolve_right full
      obtain ⟨size,e,lam,b,_,_,_,_,_,enc⟩:=accepted_tangent_mode g s m p out x (fun k=>truth.enclosed _ (valid k)) good valid full flat large ok
      refine ⟨_,reverse_index size enc,?_⟩
      rw [resize_sum,←mul_sum,anchored_zero,mul_zero]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.pair_direction
#print axioms SparseHalfSuite.ReplayBounds.velocity_exists

