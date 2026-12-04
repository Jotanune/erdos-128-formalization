import Inertia_Walks
import Main_RegionalPeel
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open CycleIndex
noncomputable section
variable {J : Type} {E : J→J→Prop}

/-- Two incidences at a vertex of the core give a two-edge shortcut on a shortest odd walk. -/
theorem shortcut (sy : Symmetric E) {n : ℕ} (odd : Odd n) (least : ∀ k,k<n → ¬OddLoop E k)
    (x : ℕ→J) (closed : x n=x 0) (edges : ∀ i,i<n → E (x i) (x (i+1)))
    {u : J} {i j : ℕ} (lt : i<j) (jn : j<n) (a : E u (x i)) (b : E u (x j)) :
    j-i=2 ∨ n-(j-i)=2 := by
  have two := concatenate (single (sy a)) (single b)
  have fwd := concatenate (segment x edges lt.le jn.le) (reverse_walk sy two)
  have pref := segment x edges (i:=0) (j:=i) (by omega) (by omega)
  simp only [Nat.sub_zero] at pref
  have other := concatenate (concatenate pref two) (segment x edges jn.le le_rfl)
  rw [closed] at other
  obtain ⟨t,nt⟩ := odd
  by_cases parity : (j-i)%2=1
  · have must : n≤j-i+2 := by
      by_contra! h
      exact least _ h ⟨⟨(j-i+2)/2,by omega⟩,x i,fwd⟩
    right;omega
  · have must : n ≤ i+2+(n-j) := by
      by_contra! h
      exact least _ h ⟨⟨(i+2+(n-j))/2,by omega⟩,x 0,other⟩
    left;omega

theorem at_most_two (sy : Symmetric E) [DecidableRel E] {n : ℕ} (big : 7≤n)
    (odd : Odd n) (least : ∀ k,k<n → ¬OddLoop E k) (x : ℕ→J) (closed : x n=x 0)
    (edges : ∀ i,i<n → E (x i) (x (i+1))) (u : J) :
    (univ.filter (fun i : Fin n=>E u (x i.val))).card≤2 := by
  classical
  by_contra! many
  let S := univ.filter (fun i : Fin n=>E u (x i.val))
  have ne : S.Nonempty := card_pos.mp (by change 2<S.card at many;omega)
  let a := S.min' ne
  have ha : a∈S := min'_mem S ne
  let T := S.erase a
  have ct : T.card=S.card-1 := card_erase_of_mem ha
  have nt : T.Nonempty := card_pos.mp (by change 2<S.card at many;omega)
  let b := T.min' nt
  have hb : b∈T := min'_mem T nt
  let U := T.erase b
  have cu : U.card=T.card-1 := card_erase_of_mem hb
  obtain ⟨c,hc⟩ : U.Nonempty := card_pos.mp (by change 2<S.card at many;omega)
  have atob : a<b := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  have btoc : b<c := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hc).2) (mem_erase.mp hc).1.symm
  have ca := (mem_filter.mp ha).2
  have cb := (mem_filter.mp (mem_erase.mp hb).2).2
  have cc := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc).2).2).2
  have ab := shortcut sy odd least x closed edges atob b.isLt ca cb
  have bc := shortcut sy odd least x closed edges btoc c.isLt cb cc
  have ac := shortcut sy odd least x closed edges (atob.trans btoc) c.isLt ca cc
  change a.val<b.val at atob;change b.val<c.val at btoc
  omega

theorem color_from_parity (sy : Symmetric E) (no : ∀ n,¬OddLoop E n) :
    ∃ c : J→Bool,∀ u v,E u v→c u≠c v := by
  classical
  let C : Setoid J := ⟨Relation.ReflTransGen E,fun a=>.refl,fun h=>Relation.ReflTransGen.symmetric sy h,
    fun p q=>p.trans q⟩
  let rep (v : J) := (Quotient.mk C v).out
  have reached (v : J) : Relation.ReflTransGen E (rep v) v := @Quotient.exact _ C _ _ (Quotient.out_eq _)
  let m (v : J) := (from_reach (reached v)).choose
  have walk v : Walk E (m v) (rep v) v := (from_reach (reached v)).choose_spec
  refine ⟨fun v=>decide (m v%2=0),fun u v edge equal=>?_⟩
  have roots : rep u=rep v := congrArg (fun q : Quotient C=>q.out)
    (@Quotient.sound _ C u v (Relation.ReflTransGen.single edge))
  have cyclic := concatenate (concatenate (walk u) (single edge)) (reverse_walk sy (walk v))
  rw [←roots] at cyclic
  apply no (m u+1+m v)
  refine ⟨⟨(m u+1+m v)/2,?_⟩,rep u,cyclic⟩
  by_cases a : m u%2=0
  · have b := of_decide_eq_true (equal.symm.trans (decide_eq_true a));omega
  · have b : m v%2≠0 := fun h=>a (of_decide_eq_true (equal.trans (decide_eq_true h)));omega
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.shortcut
#print axioms SparseHalfSuite.TraceCut.at_most_two
#print axioms SparseHalfSuite.TraceCut.color_from_parity

