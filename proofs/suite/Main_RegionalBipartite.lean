import Main_RegionalCycleCount
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open FiniteRows Minimum PathStructure DegreeReduction CycleIndex
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem peeled_bipartite (sy : Symmetric E) (tf : TriangleFree E) {w : V I} (nn : ∀ i,0≤w i)
    (X : Finset I) : ∃ c : (peeled E w X)→Bool,∀ u v,E u.val v.val→c u≠c v := by
  classical
  let R := starting E w X
  let K := peeled E w X
  let F (i j : K) := E i.val j.val
  letI : DecidableRel F := fun _ _=>inferInstanceAs (Decidable (E _ _))
  have sym : Symmetric F := fun _ _ h=>sy h
  apply color_from_parity (E:=F) sym
  by_contra! has
  let n := Nat.find has
  have least (k : ℕ) (lt : k<n) : ¬OddLoop F k := Nat.find_min has lt
  obtain ⟨odd,u,x,x0,xn,edges⟩ := Nat.find_spec has
  change Odd n at odd
  change x n=u at xn
  change ∀ t,t<n→F (x t) (x (t+1)) at edges
  have closed := xn.trans x0.symm
  have pos : 0<n := by obtain ⟨k,eq⟩ := odd;omega
  letI : NeZero n := ⟨pos.ne'⟩
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  let q (i : Fin n) : I := (x i.val).val
  have steps (i : Fin n) : E (q i) (q (i+1)) := by
    have e := edges i.val i.isLt
    change E (x i.val).val (x (i.val+1)).val at e
    have val : (i+1).val=(i.val+1)%n := by
      change (i.val+(1%n))%n=(i.val+1)%n
      rw [Nat.add_mod_mod]
    dsimp only [q];rw [val]
    by_cases h : i.val+1<n
    · simpa only [Nat.mod_eq_of_lt h] using e
    · have eq : i.val+1=n := by omega
      rw [eq,Nat.mod_self];rwa [eq,closed] at e
  have screen i := ((peeled_properties E w X).2 (q i) (x i.val).property).1
  have long := short_excluded odd sy tf X nn q steps screen
  have count (v : I) (hv : v∈K) : (univ.filter (fun i : Fin n=>E (q i) v)).card≤2 := by
    have c := at_most_two sym (by omega : 7≤n) odd least x closed edges (⟨v,hv⟩ : K)
    have filters : (univ.filter (fun i : Fin n=>E (q i) v))=
        univ.filter (fun i : Fin n=>F (⟨v,hv⟩ : K) (x i.val)) := by
      ext i;simp only [mem_filter,mem_univ,true_and];exact ⟨fun h=>sy h,fun h=>sy h⟩
    rwa [filters]
  have upper := sum_le_sum (s:=K) (fun v hv=>mul_le_mul_of_nonneg_left
    (show ((univ.filter (fun i : Fin n=>E (q i) v)).card:ℝ)≤2 by exact_mod_cast count v hv) (nn v))
  rw [←trace_count,←sum_mul] at upper
  have high i := ((peeled_properties E w X).2 (q i) (x i.val).property).2
  have lower := sum_lt_sum_of_nonempty univ_nonempty (fun i _=>high i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  have size : 19≤n := by obtain ⟨k,eq⟩ := odd;omega
  have incl : K⊆R := descending (f:=nextSet E w (2*value w R/19)) (fun s=>filter_subset _ s) R R.card
  have order := mass_mono nn incl
  have r0 : 0≤value w R := sum_nonneg fun i _=>nn i
  have prod := mul_nonneg (sub_nonneg.mpr (show (19:ℝ)≤(n:ℝ) by exact_mod_cast size)) r0
  change (∑ i,value w (traceRow E K (q i)))≤value w K*2 at upper
  change (n:ℝ)*(2*value w R/19)<∑ i,value w (traceRow E K (q i)) at lower
  nlinarith only [order,prod,upper,lower]
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.peeled_bipartite

