import ThirdFour
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction
variable {E : Rel₁₂} {p n m d : ℕ}


/-- For an edge to a later column reject earlier common neighbours
and insist on the canonical order within old incidence classes. -/
def legal (p n d x : ℕ) : Bool :=
  fourMask.testBit (row p n ||| (x <<< (n+1))) &&
  (List.range d).all fun j =>
    !x.testBit j ||
    ((row p n &&& row p (n+1+j)) == 0 &&
      (j == 0 || x.testBit (j-1) || row p (n+1+j) != row p (n+j)))

theorem no_triangle (sy : Symmetric E) (tf : TriangleFree E)
    (r k : V₁₂) (front : Prefix E p r.val) (e : E r k) :
    row p r &&& row p k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,Bool.and_eq_true]
  rintro ⟨u,v⟩
  by_cases small : i<12
  · have a := (front ⟨i,small⟩ r).mp u
    have b := (front ⟨i,small⟩ k).mp v
    exact tf _ _ _ a.2.2 e (sy b.2.2)
  · simp only [row,Nat.testBit_mod_two_pow,small,decide_false,Bool.false_and,
      Bool.false_eq_true] at u

theorem step [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (reg : ∀ i,(univ.filter (E i)).card=4)
    (r : V₁₂) (front : Prefix E p r.val) (sorted : Ordered E p r)
    (count : r.val+d=11) :
    ∃ x ∈ List.range (2^d), legal p r.val d x = true ∧
        Prefix E (append p r.val x) (r.val+1) := by
  obtain ⟨m,v,size⟩ := actual _ (reg r)
  obtain ⟨x,small,eq,matchRow⟩ := block_word sy ir r front v
  refine ⟨x,List.mem_range.mpr (by rw [show d=11-r.val by omega];exact small),
    ?_,
    extend r.isLt front x matchRow⟩
  rw [legal,Bool.and_eq_true,←eq]
  refine ⟨size,List.all_eq_true.mpr ?_⟩
  intro j hj
  rw [List.mem_range] at hj
  by_cases no : x.testBit j = false
  · simp [no]
  have yes := Bool.eq_true_of_not_eq_false no
  let k : V₁₂:=⟨r.val+1+j,by omega⟩
  have adj : E r k := (matchRow k (by dsimp [k];omega)).mp (by simpa [k] using yes)
  have noTri := no_triangle sy tf r k front adj
  rw [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  refine Or.inr ⟨noTri,?_⟩
  by_cases z : j=0
  · simp [z]
  by_cases different : row p (r.val+1+j) ≠ row p (r.val+j)
  · simp [different]
  let l : V₁₂ := ⟨r.val+j,by omega⟩
  have rl : r<l:=by simpa only [Fin.lt_def,l] using (show r.val<r.val+j by omega)
  have lk : l<k:=by simp only [Fin.lt_def,l,k];omega
  have ed := sorted l k rl lk (not_not.mp different).symm adj
  have on := (matchRow l rl).mpr ed
  rw [show l.val-(r.val+1)=j-1 by dsimp [l];omega] at on
  simp [on]

def walk (accept : ℕ→Bool) : ℕ→ℕ→Bool
  | 0,p=>accept p
  | d+1,p=>
    let n:=11-d
    (List.range (2^d)).all fun x=> !legal p n d x || walk accept d (append p n x)

/-- Every branch of a finite prefix enumeration need only be checked
after ordering. This implication never assumes the graph has
distinct rows. -/
theorem exhaust [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (reg : ∀ i,(univ.filter (E i)).card=4)
    {accept : ℕ→Bool} (success : walk accept d p = true)
    (front : Prefix E p n) (count : n+d=12) :
    ∃ (π : Equiv.Perm V₁₂) (q : ℕ),accept q=true ∧ Prefix (pull E π) q 12 := by
  induction d generalizing E p n with
  | zero =>
    have eq : n=12 := by omega
    subst n
    exact ⟨1,p,success,front⟩
  | succ d ih =>
    let r : V₁₂:=⟨n,by omega⟩
    obtain ⟨σ,h,ord⟩:=order_next r front
    have s : Symmetric (pull E σ):=fun _ _ he=>sy he
    have l : Irreflexive (pull E σ):=fun _=>ir _
    have t : TriangleFree (pull E σ):=fun _ _ _=>tf _ _ _
    have f (i) : (univ.filter (pull E σ i)).card=4 :=
      (rename_count (E (σ i)) σ).trans (reg _)
    obtain ⟨x,hx,real,next⟩:=step (d:=d) s l t f r h ord (by dsimp [r];omega)
    rw [walk] at success
    have ok := List.all_eq_true.mp success x hx
    rw [show 11-d=r.val by dsimp [r];omega,real,Bool.not_true,Bool.false_or] at ok
    obtain ⟨π,q,y,k⟩:=ih s l t f ok next (by dsimp [r];omega)
    exact ⟨σ*π,q,y,k⟩

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.no_triangle
#print axioms SparseHalfSuite.Graphon.Third.Census.step
#print axioms SparseHalfSuite.Graphon.Third.Census.exhaust
