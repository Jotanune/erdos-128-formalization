import Inertia_LongCycle
import Inertia_InducedPath
namespace SparseHalfSuite.CycleIndex
variable {J : Type} {E : J→J→Prop}

def Walk (E : J→J→Prop) (n : ℕ) (u v : J) : Prop :=
  ∃ x : ℕ→J,x 0=u ∧ x n=v ∧ ∀ i,i<n → E (x i) (x (i+1))

theorem stay (u : J) : Walk E 0 u u := ⟨fun _=>u,rfl,rfl,by omega⟩

theorem single {u v : J} (h : E u v) : Walk E 1 u v := by
  refine ⟨fun i=>if i=0 then u else v,by simp,by simp,?_⟩
  intro i hi;have : i=0 := by omega
  simpa [this] using h

theorem concatenate {m n : ℕ} {a b c : J} (left : Walk E m a b) (right : Walk E n b c) :
    Walk E (m+n) a c := by
  obtain ⟨x,xa,xb,xe⟩ := left
  obtain ⟨y,yb,yc,ye⟩ := right
  let z (i : ℕ) := if i<m then x i else y (i-m)
  have past {i : ℕ} (h : m ≤ i) : z i=y (i-m) := if_neg (by omega)
  have prior {i : ℕ} (h : i ≤ m) : z i=x i := by
    rcases h.lt_or_eq with lt|rfl
    · exact if_pos lt
    · simp [z,yb,xb]
  refine ⟨z,(prior (Nat.zero_le _)).trans xa,by rw [past (by omega),Nat.add_sub_cancel_left,yc],?_⟩
  intro i hi
  by_cases early : i<m
  · rw [prior (by omega),prior (by omega)];exact xe i early
  · rw [past (by omega),past (by omega),show i+1-m=(i-m)+1 by omega];exact ye _ (by omega)

theorem reverse_walk (sy : Symmetric E) {m : ℕ} {a b : J} (w : Walk E m a b) : Walk E m b a := by
  obtain ⟨x,x0,xm,h⟩ := w
  refine ⟨fun i=>x (m-i),by simpa using xm,by simpa using x0,?_⟩
  intro i hi
  have step := sy (h (m-(i+1)) (by omega))
  simpa only [show m-(i+1)+1=m-i by omega] using step

theorem segment (x : ℕ→J) {n : ℕ} (edges : ∀ i,i<n → E (x i) (x (i+1)))
    {i j : ℕ} (ij : i≤j) (jn : j≤n) : Walk E (j-i) (x i) (x j) := by
  refine ⟨fun k=>x (i+k),by simp,congrArg x (show i+(j-i)=j by omega),?_⟩
  intro k hk;exact edges (i+k) (by omega)

theorem from_reach {u v : J} (h : Relation.ReflTransGen E u v) : ∃ n,Walk E n u v := by
  induction h with
  | refl=>exact ⟨_,stay _⟩
  | tail _ edge ih=>
    obtain ⟨n,w⟩ := ih
    exact ⟨_,concatenate w (single edge)⟩

def OddLoop (E : J→J→Prop) (n : ℕ) := Odd n ∧ ∃ v,Walk E n v v

/-- Distances from a fixed root give a bipartition if every closed walk is even. -/
theorem parity_coloring (sy : Symmetric E) (root : J)
    (reachable : ∀ j,Relation.ReflTransGen E root j) (no : ∀ n,¬OddLoop E n) :
    ∃ c : J→Bool,∀ u v,E u v → c u≠c v := by
  classical
  let n (j : J) := (from_reach (reachable j)).choose
  have w (j : J) : Walk E (n j) root j := (from_reach (reachable j)).choose_spec
  refine ⟨fun j=>decide (n j%2=0),?_⟩
  intro u v edge eq
  have walk := concatenate (concatenate (w u) (single edge)) (reverse_walk sy (w v))
  have noOdd := no (n u+1+n v)
  apply noOdd
  refine ⟨⟨(n u+1+n v)/2,?_⟩,root,walk⟩
  by_cases p : n u%2=0
  · have q : n v%2=0 := of_decide_eq_true (eq.symm.trans (decide_eq_true p))
    omega
  · have q : n v%2≠0 := by intro q;apply p;exact of_decide_eq_true (eq.trans (decide_eq_true q))
    omega

end SparseHalfSuite.CycleIndex
#print axioms SparseHalfSuite.CycleIndex.stay
#print axioms SparseHalfSuite.CycleIndex.single
#print axioms SparseHalfSuite.CycleIndex.concatenate
#print axioms SparseHalfSuite.CycleIndex.reverse_walk
#print axioms SparseHalfSuite.CycleIndex.segment
#print axioms SparseHalfSuite.CycleIndex.from_reach
#print axioms SparseHalfSuite.CycleIndex.parity_coloring
