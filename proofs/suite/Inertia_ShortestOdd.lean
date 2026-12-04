import Inertia_Walks
import Inertia_PentagonFrame
open R3Spectral
namespace SparseHalfSuite.CycleIndex
noncomputable section
variable {J : Type}

theorem shortest_chords {E : J→J→Prop} (sy : Symmetric E) {n : ℕ} (odd : Odd n)
    (shortest : ∀ k,k<n → ¬OddLoop E k) (x : ℕ→J) (closed : x n=x 0)
    (edges : ∀ t,t<n → E (x t) (x (t+1))) {i j : ℕ}
    (ij : i<j) (jn : j<n) (edge : E (x i) (x j)) : i+1=j ∨ (i=0 ∧ j+1=n) := by
  by_contra miss
  have forward := concatenate (segment x edges ij.le jn.le) (single (sy edge))
  have prefixWalk := segment x edges (i:=0) (j:=i) (by omega) (by omega)
  simp only [Nat.sub_zero] at prefixWalk
  have around := concatenate (concatenate prefixWalk (single edge)) (segment x edges jn.le le_rfl)
  rw [closed] at around
  have d1 : j-i+1<n := by omega
  have d2 : i+1+(n-j)<n := by omega
  obtain ⟨t,nt⟩ := odd
  by_cases parity : (j-i+1)%2=1
  · exact shortest _ d1 ⟨⟨(j-i+1)/2,by omega⟩,x i,forward⟩
  · exact shortest _ d2 ⟨⟨(i+1+(n-j))/2,by omega⟩,x 0,around⟩

theorem pentagon_of_odd [Fintype J] [DecidableEq J] (A : M J) (tf : R4Sphere.TF A)
    (index : Schur.IndexAtMost 3 (fun x=>form A x x))
    (existsOdd : ∃ n,OddLoop (fun i j=>A i j=1) n) :
    ∃ c : Fin 5→J,∀ i j,A (c i) (c j)=if FiniteCheck.Pentagon.adjacent i j then 1 else 0 := by
  classical
  let E i j := A i j=1
  let n := Nat.find existsOdd
  have least (k : ℕ) (lt : k<n) : ¬OddLoop E k := Nat.find_min existsOdd lt
  obtain ⟨odd,u,x,x0,xn,edges⟩ := Nat.find_spec existsOdd
  change Odd n at odd
  change x n=u at xn
  change ∀ t,t<n → E (x t) (x (t+1)) at edges
  have closed := xn.trans x0.symm
  have sy : Symmetric E := fun _ _ h=>(tf.symmetry _ _).trans h
  have noLoop (i : J) : ¬E i i := by change A i i≠1;rw [tf.diagonal];norm_num
  have ne1 : n≠1 := by
    intro eq
    have e := edges 0 (by omega)
    simp only [Nat.zero_add] at e
    rw [←eq,closed] at e;exact noLoop _ e
  have ne3 : n≠3 := by
    intro eq
    have a := edges 0 (by omega)
    have b := edges 1 (by omega)
    have c := edges 2 (by omega)
    change A (x 2) (x 3)=1 at c
    rw [←eq,closed] at c
    have impossible := tf.triangle (x 0) (x 1) (x 2)
    change A (x 0) (x 1)=1 at a
    change A (x 1) (x 2)=1 at b
    rw [a,b,c] at impossible;norm_num at impossible
  have pos : 5≤n := by obtain ⟨k,eq⟩ := odd;omega
  let φ (i : Fin n) := x i.val
  have frame (i j : Fin n) : A (φ i) (φ j)=cycle i j := by
    unfold cycle
    by_cases contact : i.val+1=j.val ∨ j.val+1=i.val ∨ (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n)
    · rw [if_pos contact]
      rcases contact with ij|ji|⟨i0,jend⟩|⟨j0,iend⟩
      · have h := edges i.val i.isLt;rw [ij] at h;exact h
      · have h := edges j.val j.isLt;rw [ji] at h;exact sy h
      · have wrap := edges j.val j.isLt
        rw [jend,closed,←i0] at wrap;exact sy wrap
      · have wrap := edges i.val i.isLt
        rw [iend,closed,←j0] at wrap;exact wrap
    · rw [if_neg contact]
      apply (tf.entries _ _).resolve_right
      intro one
      rcases lt_trichotomy i.val j.val with lt|eq|gt
      · have h := shortest_chords sy odd least x closed edges lt j.isLt one
        exact contact (h.elim Or.inl (fun h=>Or.inr (Or.inr (Or.inl h))))
      · have e : i=j := Fin.ext eq
        subst j;exact noLoop _ one
      · have h := shortest_chords sy odd least x closed edges gt i.isLt (sy one)
        exact contact (h.elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  have le := without_long_cycle A index odd φ frame
  have five : n=5 := by omega
  let c (i : Fin 5) : Fin n := ⟨i.val,by omega⟩
  refine ⟨φ ∘ c,fun i j=>?_⟩
  have eq := frame (c i) (c j)
  have cyclic : ∀ i j : Fin 5,@cycle 5 i j=(if FiniteCheck.Pentagon.adjacent i j then 1 else 0) := by
    have truth : ∀ a b : Fin 5,(a.val+1=b.val ∨ b.val+1=a.val ∨ (a.val=0 ∧ b.val+1=5) ∨ (b.val=0 ∧ a.val+1=5)) ↔ FiniteCheck.Pentagon.adjacent a b=true := by decide
    intro a b;unfold cycle
    by_cases h : FiniteCheck.Pentagon.adjacent a b=true
    · rw [if_pos ((truth a b).mpr h),if_pos h]
    · rw [if_neg (fun p=>h ((truth a b).mp p)),if_neg h]
  change A (φ (c i)) (φ (c j))=_
  rw [eq,←cyclic];unfold cycle;simp [c,five]
end
end SparseHalfSuite.CycleIndex
#print axioms SparseHalfSuite.CycleIndex.shortest_chords
#print axioms SparseHalfSuite.CycleIndex.pentagon_of_odd
