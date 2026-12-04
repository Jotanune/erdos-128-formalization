import Main_RegionalBipartite
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open TraceCut CycleIndex DegreeReduction FiniteRows Minimum PathStructure
noncomputable section
variable {I : Type} {E : I→I→Prop}

theorem shortest_is_simple {n : ℕ} (odd : Odd n) (least : ∀ k,k<n→¬OddLoop E k)
    (x : ℕ→I) (closed : x n=x 0) (edges : ∀ i,i<n→E (x i) (x (i+1))) :
    Function.Injective (fun i : Fin n=>x i.val) := by
  have separate {a b : ℕ} (lt : a<b) (bn : b<n) (eq : x a=x b) : False := by
    have mid := segment x edges lt.le bn.le
    rw [← eq] at mid
    have left := segment x edges (i:=0) (j:=a) (by omega) (by omega)
    rw [Nat.sub_zero,eq] at left
    have rest := concatenate left (segment x edges bn.le le_rfl)
    rw [closed] at rest
    obtain ⟨k,hn⟩ := odd
    by_cases h : (b-a)%2=1
    · exact least _ (by omega) ⟨⟨(b-a)/2,by omega⟩,x a,mid⟩
    · exact least _ (by omega) ⟨⟨(a+(n-b))/2,by omega⟩,x 0,rest⟩
  intro i j eq
  rcases lt_trichotomy i.val j.val with l|h|r
  · exact (separate l j.isLt eq).elim
  · exact Fin.ext h
  · exact (separate r i.isLt eq.symm).elim

theorem removal_or_coloring [Fintype I] [DecidableEq I] [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {p : V I} (hp : capacities p) :
    (∃ i,value p (traceRow E univ i)≤(8/15)*(1-p i)) ∨
    ∃ c : I→Bool,∀ u v,E u v→c u≠c v := by
  classical
  by_cases small : ∃ i,value p (traceRow E univ i)≤(8/15)*(1-p i)
  · exact Or.inl small
  right;apply color_from_parity sy
  by_contra! has
  let n := Nat.find has
  have least (k : ℕ) (lt : k<n) : ¬OddLoop E k := Nat.find_min has lt
  obtain ⟨odd,u,x,x0,xn,edges⟩ := Nat.find_spec has
  change Odd n at odd
  change x n=u at xn
  change ∀ t,t<n→E (x t) (x (t+1)) at edges
  have closed := xn.trans x0.symm
  have ne1 : n≠1 := by intro eq;have e:=edges 0 (by omega);simp only [Nat.zero_add,← eq,closed] at e;exact ir _ e
  have ne3 : n≠3 := by
    intro eq
    have a := edges 0 (by omega)
    have b := edges 1 (by omega)
    have c := edges 2 (by omega)
    change E (x 2) (x 3) at c
    rw [← eq,closed] at c
    exact tf _ _ _ a b c
  have size : 5≤n := by obtain ⟨k,h⟩:=odd;omega
  letI : NeZero n := ⟨by omega⟩
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let q (i : Fin n) := x i.val
  have steps (i : Fin n) : E (q i) (q (i+1)) := by
    have e := edges i.val i.isLt
    have val : (i+1).val=(i.val+1)%n := by change (i.val+(1%n))%n=_;rw [Nat.add_mod_mod]
    dsimp only [q];rw [val]
    by_cases h : i.val+1<n
    · simpa only [Nat.mod_eq_of_lt h] using e
    · have eq : i.val+1=n := by omega
      rw [eq,Nat.mod_self];rwa [eq,closed] at e
  have count (v : I) : (univ.filter (fun i : Fin n=>E (q i) v)).card≤2 := by
    by_cases big : 7≤n
    · have c := at_most_two sy big odd least x closed edges v
      have filters : (univ.filter (fun i : Fin n=>E (q i) v))=
          univ.filter (fun i : Fin n=>E v (x i.val)) := by
        ext i;simp only [mem_filter,mem_univ,true_and];exact ⟨fun h=>sy h,fun h=>sy h⟩
      rwa [filters]
    · have c := independence_count odd q steps sy tf v;omega
  have upper := sum_le_sum (s:=univ) (fun v _=>mul_le_mul_of_nonneg_left
    (show ((univ.filter (fun i : Fin n=>E (q i) v)).card:ℝ)≤2 by exact_mod_cast count v) (hp.1 v))
  rw [←trace_count,←sum_mul,hp.2,one_mul] at upper
  have mass : (∑ i,p (q i))≤1 := by
    rw [← Finset.sum_image (shortest_is_simple odd least x closed edges).injOn]
    exact (sum_le_univ_sum_of_nonneg (fun a=>hp.1 a)).trans_eq hp.2
  push_neg at small
  have lower := sum_lt_sum_of_nonempty univ_nonempty (fun i (_ : i∈univ)=>small (q i))
  rw [←Finset.mul_sum,Finset.sum_sub_distrib] at lower
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at lower
  have n5 : (5:ℝ)≤n := by exact_mod_cast size
  linarith
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.shortest_is_simple
#print axioms SparseHalfSuite.PetersenPieces.removal_or_coloring
