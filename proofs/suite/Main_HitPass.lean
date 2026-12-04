import Main_IntervalRows
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def hitBox (w dir : Vec) (idx : ℕ→ℕ) (hit : ℕ) (high : Bool) (t : Box) (a : Vec) (k : ℕ) :=
  if idx k=hit then (if high then SpectralReplay.get w (idx k) else z)
  else (SpectralReplay.get a (idx k)).add (t.mul (SpectralReplay.get dir k))

def interiorTest (w : Vec) (i : ℕ) (b : Box) : Prop := 0<b.lo ∧ b.hi<(SpectralReplay.get w i).lo

def hitPass (keys : List ℕ) (w dir : Vec) (idx : ℕ→ℕ) (hit : ℕ) (high : Bool) (t : Box) (a : Vec) : Option Vec :=
  forIn (m:=Option) keys a (fun k row=>do
    let i := idx k
    if i==hit then return .yield (row.set! i (if high then SpectralReplay.get w i else z))
    else
      let y := (SpectralReplay.get row i).add (t.mul (SpectralReplay.get dir k))
      guard (0<y.lo && y.hi<(SpectralReplay.get w i).lo)
      return .yield (row.set! i y))

theorem hit_cons (k : ℕ) (keys : List ℕ) (w dir : Vec) (idx : ℕ→ℕ) (hit : ℕ) (high : Bool) (t : Box) (a out : Vec)
    (ok : hitPass (k::keys) w dir idx hit high t a=some out) :
    let b := hitBox w dir idx hit high t a k
    (idx k≠hit → interiorTest w (idx k) b) ∧ hitPass keys w dir idx hit high t (a.set! (idx k) b)=some out := by
  intro b
  by_cases same : idx k=hit
  · have eq : hitPass (k::keys) w dir idx hit high t a=hitPass keys w dir idx hit high t (a.set! (idx k) b) := by
      simp only [hitPass,List.forIn_cons,same,beq_self_eq_true,if_true,pure,Bind.bind,Option.bind,b,hitBox]
    exact ⟨fun h=>False.elim (h same),eq ▸ ok⟩
  · let y := (SpectralReplay.get a (idx k)).add (t.mul (SpectralReplay.get dir k))
    have no : (idx k==hit)=false := beq_eq_false_iff_ne.mpr same
    have rhs : b=y := by simp [b,hitBox,same,y]
    by_cases check : 0<y.lo ∧ y.hi<(SpectralReplay.get w (idx k)).lo
    · have eq : hitPass (k::keys) w dir idx hit high t a=hitPass keys w dir idx hit high t (a.set! (idx k) y) := by
        simp only [hitPass,List.forIn_cons,no,Bool.false_eq_true,if_false]
        dsimp only [y] at check ⊢
        simp [check.1,check.2,guard,pure,Bind.bind,Option.bind]
      exact ⟨fun _=>rhs ▸ check,by rw [rhs,←eq];exact ok⟩
    · have reject : (decide (0<y.lo) && decide (y.hi<(SpectralReplay.get w (idx k)).lo))=false := by simpa using check
      simp only [hitPass,List.forIn_cons,no,Bool.false_eq_true,if_false] at ok
      dsimp only [y] at reject
      simp [reject,guard,Bind.bind,Option.bind] at ok

theorem hit_pass_exact (keys : List ℕ) (w dir : Vec) (idx : ℕ→ℕ) (hit : ℕ) (high : Bool) (t : Box) (a out : Vec)
    (uniq : (keys.map idx).Nodup) (valid : ∀ k∈keys,idx k<a.size)
    (ok : hitPass keys w dir idx hit high t a=some out) :
    out.size=a.size ∧
    (∀ k∈keys,SpectralReplay.get out (idx k)=hitBox w dir idx hit high t a k ∧
      (idx k≠hit → interiorTest w (idx k) (SpectralReplay.get out (idx k)))) ∧
    ∀ i,(∀ k∈keys,idx k≠i) → SpectralReplay.get out i=SpectralReplay.get a i := by
  induction keys generalizing a with
  | nil=>simp [hitPass,pure] at ok;subst out;simp
  | cons k ks ih=>
    let b := hitBox w dir idx hit high t a k
    let next := a.set! (idx k) b
    have step := hit_cons k ks w dir idx hit high t a out ok
    have pair := List.nodup_cons.mp (show (idx k::ks.map idx).Nodup from uniq)
    have fresh {l : ℕ} (h : l∈ks) : idx k≠idx l := fun e=>pair.1 (e ▸ List.mem_map.mpr ⟨l,h,rfl⟩)
    have size : next.size=a.size := Array.size_setIfInBounds
    have can := valid k (by simp)
    obtain ⟨sz,visited,rest⟩ := ih next pair.2 (fun l h=>size ▸ valid l (by simp [h])) step.2
    refine ⟨sz.trans size,fun l h=>?_,fun i h=>?_⟩
    · rcases List.mem_cons.mp h with same|later
      · subst l
        have eq := rest (idx k) (fun l mem=>Ne.symm (fresh mem))
        change SpectralReplay.get out (idx k)=SpectralReplay.get (a.set! (idx k) b) (idx k) at eq
        rw [get_after _ _ _ _ can,if_pos rfl] at eq
        exact ⟨eq,eq.symm ▸ step.1⟩
      · have val := visited l later
        have eq : SpectralReplay.get next (idx l)=SpectralReplay.get a (idx l) := by
          exact (get_after a b _ _ can).trans (if_neg (fresh later))
        have keep : hitBox w dir idx hit high t next l=hitBox w dir idx hit high t a l := by simp only [hitBox,eq]
        exact ⟨val.1.trans keep,val.2⟩
    · have eq := rest i (fun l hl=>h l (by simp [hl]))
      exact eq.trans ((get_after a b _ i can).trans (if_neg (h k (by simp))))
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.hit_cons
#print axioms SparseHalfSuite.ReplayBounds.hit_pass_exact

