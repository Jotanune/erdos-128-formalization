import Main_IntervalTrailing
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def machineRect (rows : List ℕ) (pivot : Box) (j : ℕ) (top : Vec) (M : Mat) : Mat :=
  forIn (m:=Id) rows M (fun k a=>
    let row := a[k]!
    let mult := (SpectralReplay.get row j).div pivot
    ForInStep.yield (a.set! k (rowPass (upperRow a.size j) top mult row)))

theorem fixed_rectangle (rows : List ℕ) (M : Mat) (pivot : Box) (j : ℕ) (top : Vec) :
    machineRect rows pivot j top M=rectPass rows (upperRow M.size j) pivot j top M := by
  induction rows generalizing M with
  | nil=>rfl
  | cons i rows ih=>
    simp only [machineRect,rectPass,List.forIn_cons,Bind.bind,pure] at ih ⊢
    simpa only [Array.set!,Array.size_setIfInBounds] using ih (M.set! i
      (rowPass (upperRow M.size j) top ((SpectralReplay.get M[i]! j).div pivot) M[i]!))

abbrev ScanState := MProd (Option Bool) (MProd Mat ℕ)

def stepMachine (j : ℕ) (s : ScanState) : ForInStep ScanState :=
  let M := s.snd.fst
  let c := s.snd.snd
  let b := atM M j j
  let commit (k : ℕ) : ScanState := ⟨none,machineRect (upperRow M.size j) b j M[j]! M,k⟩
  if !b.avoidZero then .done ⟨some false,M,c⟩ else
    if b.hi<0 then .yield (commit (c+1)) else .yield (commit c)

def scan (s : List ℕ) (M : Mat) (c : ℕ) : Bool :=
  let z := forIn (m:=Id) s (⟨none,M,c⟩ : ScanState) stepMachine
  match z.snd with
  | ⟨_,k⟩ => match z.fst with
    | none => k==1
    | some b=>b

theorem archived_scan (M : Mat) : oneNegative M=scan (List.range M.size) M 0 := rfl

theorem scan_cons (i : ℕ) (s : List ℕ) (M : Mat) (c : ℕ) :
    scan (i::s) M c = if (atM M i i).avoidZero then
      scan s (pivotPass M i) (if (atM M i i).hi<0 then c+1 else c) else false := by
  cases b : (atM M i i).avoidZero <;> by_cases neg : (atM M i i).hi<0
  all_goals simp only [scan,List.forIn_cons,stepMachine,b,neg,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_false,if_true,Bind.bind,pure,fixed_rectangle,pivotPass]

def realPivots : ℕ→ℕ→(ℕ→ℕ→ℝ)→List ℝ
  | 0,_,_=>[]
  | t+1,j,A=>A j j :: realPivots t (j+1) (lowerUpdate A j)

theorem scan_sound (len j n : ℕ) (M : Mat) (A : ℕ→ℕ→ℝ) (c : ℕ) (size : j+len=n)
    (sq : Square M n) (tail : Tail M A n j)
    (ok : scan (List.range' j len) M c=true) :
    (∀ v∈realPivots len j A,v≠0) ∧ c+((realPivots len j A).filter (·<0)).length=1 := by
  induction len generalizing j M A c with
  | zero=>simpa [scan,realPivots,pure] using ok
  | succ t ih=>
    have valid : j<n := by omega
    let pivot := atM M j j
    rw [List.range'_succ,scan_cons] at ok
    cases guard : pivot.avoidZero with
    | false=>change (atM M j j).avoidZero=false at guard;simp [guard] at ok
    | true=>
      change (atM M j j).avoidZero=true at guard
      simp only [guard,if_true] at ok
      have step := trailing_step M A sq valid tail guard
      have one := tail j valid le_rfl j valid le_rfl
      have sgn := (pivot_sign one guard).1
      have non := exclude_zero one guard
      obtain ⟨nodes,pay⟩ := ih (j+1) (pivotPass M j) (lowerUpdate A j) _ (by omega) step.1 step.2 ok
      refine ⟨fun v hv=>?_ ,?_⟩
      · rcases List.mem_cons.mp hv with h|h
        · exact h ▸ non
        · exact nodes v h
      · by_cases neg : (atM M j j).hi<0
        · have e := sgn.mp neg
          simp [neg] at pay;simp [realPivots,e];omega
        · have e := mt sgn.mpr neg
          simpa [realPivots,e,neg] using pay

theorem one_negative_sound (M : Mat) (A : ℕ→ℕ→ℝ) (sq : Square M M.size)
    (data : ∀ i<M.size,∀ j<M.size,Encloses (atM M i j) (A i j)) (ok : oneNegative M=true) :
    (∀ v∈realPivots M.size 0 A,v≠0) ∧ ((realPivots M.size 0 A).filter (·<0)).length=1 := by
  rw [archived_scan,List.range_eq_range'] at ok
  simpa using scan_sound M.size 0 M.size M A 0 (by omega) sq (fun i hi _ j hj _=>data i hi j hj) ok
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.fixed_rectangle
#print axioms SparseHalfSuite.ReplayBounds.archived_scan
#print axioms SparseHalfSuite.ReplayBounds.scan_cons
#print axioms SparseHalfSuite.ReplayBounds.scan_sound
#print axioms SparseHalfSuite.ReplayBounds.one_negative_sound

