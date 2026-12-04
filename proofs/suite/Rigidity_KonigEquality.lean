import Rigidity_KonigOpposite
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

/-- Equality in the product capacity bound makes the entire nonisolated
support a biclique, including pairs not selected by the transport. -/
theorem tight_biclique (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J)
    (an : ∀ i,0<a i) (bn : ∀ j,0<b j) (u : I×J→ℝ) (plan : Subplan E a b u)
    (paid : ∀ i j,E i j → (∑ k,u (i,k))=a i ∧ incoming u j=b j)
    (full : oppositeEnergy E a b=(∑ j,incoming u j)^2) {i : I} {j : J}
    (hi : ∃ t,E i t) (hj : ∃ s,E s j) : E i j := by
  classical
  let d (s : I):=∑ t,u (s,t)
  let c:=incoming u
  have dn (s : I) : 0≤d s:=sum_nonneg fun t _=>plan.1 _
  have cn (t : J) : 0≤c t:=sum_nonneg fun s _=>plan.1 _
  have cash : (∑ s,d s)=∑ t,c t:=Finset.sum_comm
  have every (s : I) (t : J) :
      a s*(if E s t then b t else 0)+d s*(if E s t then 0 else c t)=d s*c t := by
    by_cases edge : E s t
    · obtain ⟨ds,ct⟩:=paid s t edge
      change d s=a s at ds;change c t=b t at ct;simp [edge,ds,ct]
    · simp [edge]
  have budget : oppositeEnergy E a b+(∑ s,∑ t,d s*(if E s t then 0 else c t))=(∑ t,c t)^2 := by
    unfold oppositeEnergy
    simp only [sum_filter,mul_sum,←sum_add_distrib,every]
    simp only [←mul_sum,←sum_mul,cash,pow_two]
  have zero : (∑ s,∑ t,d s*(if E s t then 0 else c t))=0 := by
    change oppositeEnergy E a b=(∑ t,c t)^2 at full;linarith
  have nonneg (s : I) (t : J) : 0≤d s*(if E s t then 0 else c t) := by
    apply mul_nonneg (dn s);split_ifs <;> first | exact cn _ | rfl
  have cell : d i*(if E i j then 0 else c j)≤∑ s,∑ t,d s*(if E s t then 0 else c t) :=
    (single_le_sum (f:=fun t=>d i*(if E i t then 0 else c t)) (fun t _=>nonneg i t) (mem_univ j)).trans
      (single_le_sum (f:=fun s=>∑ t,d s*(if E s t then 0 else c t)) (fun s _=>sum_nonneg fun t _=>nonneg s t) (mem_univ i))
  obtain ⟨t,et⟩:=hi;obtain ⟨s,es⟩:=hj
  have ds : d i=a i:=(paid i t et).1
  have ct : c j=b j:=(paid s j es).2
  have pos : 0<d i*c j:=by rw [ds,ct];exact mul_pos (an i) (bn j)
  by_contra miss
  rw [if_neg miss,zero] at cell;exact pos.not_ge cell
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.tight_biclique

