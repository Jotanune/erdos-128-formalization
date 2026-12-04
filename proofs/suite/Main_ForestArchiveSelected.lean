import Main_ForestArchiveRegistry
namespace SparseHalfSuite.Cuts.Archive
open Forest

/-- Missing, passing and invalid entries are distinguished. A bad geometric
reference invalidates the entire evaluation even in an intermediate release. -/
def Shape.inspect (book : ℕ→Option CertifiedBox) : Shape→Box→Option ℕ
  | .leaf e _,box => match book e with
    | none=>some 0
    | some row=>if fitsBox box row.region.box then some 1 else none
  | .split j l r,box=>do
    let atMid:=midpoint box j
    let a←l.inspect book (leftBox box j atMid)
    let b←r.inspect book (rightBox box j atMid)
    return a+b

theorem inspected_support (t : Shape) (book : ℕ→Option CertifiedBox) (b : Box) {n : ℕ}
    (pass : t.inspect book b=some n) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :
    n≤t.count ∧ AllLeaves (fun cell e=> (book e).isSome=true→MixedBox (T:ℝ) cell) b (t.partition b) := by
  induction t generalizing b n with
  | leaf e tag =>
    cases h : book e with
    | none =>
      simp only [Shape.inspect,h,Option.some.injEq] at pass
      subst n
      exact ⟨Nat.zero_le _,by simp [Shape.partition,AllLeaves,h]⟩
    | some row =>
      by_cases good : fitsBox b row.region.box=true
      · simp only [Shape.inspect,h,good,if_true,Option.some.injEq] at pass
        subst n
        refine ⟨le_rfl,?_⟩
        intro _ x z i L point outer pure neigh
        exact row.law lo hi x z i L (inherits_box (fits_box_sound good) point) outer pure neigh
      · simp [Shape.inspect,h,good] at pass
  | split j l r hl hr =>
    cases L : l.inspect book (leftBox b j (midpoint b j)) with
    | none => simp [Shape.inspect,L] at pass
    | some a =>
      cases R : r.inspect book (rightBox b j (midpoint b j)) with
      | none => simp [Shape.inspect,L,R] at pass
      | some c =>
        have ac : a+c=n := by simpa [Shape.inspect,L,R] using pass
        obtain ⟨boundL,goodL⟩:=hl _ L
        obtain ⟨boundR,goodR⟩:=hr _ R
        exact ⟨ac ▸ Nat.add_le_add boundL boundR,goodL,goodR⟩

def upperMeasured (s : String) (book : ℕ→Option CertifiedBox) (n : ℕ) :=
  match readForest s with
  | none=>false
  | some (_,r)=>decide (r.inspect book (forestRoot true)=some n)

theorem measured_upper {s : String} {nl nr n : ℕ} (book : ℕ→Option CertifiedBox)
    (sizes : census s nl nr=true) (passed : upperMeasured s book n=true)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :
    ∃ l r, readForest s=some (l,r) ∧ r.count=nr ∧ r.inspect book (forestRoot true)=some n ∧
      AllLeaves (fun box e=>(book e).isSome=true→MixedBox (T:ℝ) box)
        (forestRoot true) (r.partition (forestRoot true)) := by
  obtain ⟨l,r,h,_,total⟩:=read_census sizes
  have checked : r.inspect book (forestRoot true)=some n:=by simpa only [upperMeasured,h,decide_eq_true_eq] using passed
  exact ⟨l,r,h,total,checked,(inspected_support r book _ checked lo hi).2⟩

end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.measured_upper
#print axioms SparseHalfSuite.Cuts.Archive.inspected_support
