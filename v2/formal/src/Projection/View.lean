import Projection.Palette

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/- Re-order a rooted block and one of the two flags into a cached deletion.
The witness only touches positions, so no injectivity of the sampled
vertices is used. -/
variable {r m d p e v : ℕ} {a : Matrix} {T : Book}

def lifts (r m d p e : ℕ) (side : Bool) :=
  testsPerm (r+m) p && each (r+m) fun i=>
    pos e (pos p i) == pos d (if side && decide (r≤i) then i+m else i)

def highlight (r m p v : ℕ) := bitsOf m fun j=>rev v (pos p (r+j))

theorem highlight_test {σ τ : Sym (r+m)} (hv : testsPerm (r+m) v=true)
    (hp : ∀ i,(σ i).val = pos p i.val) (he : ∀ i,(τ i).val = pos v i.val)
    (i : Fin (r+m)) :
    decide (r≤i.val)=(highlight r m p v).testBit (τ.symm (σ i)).val := by
  have inv (k : Fin (r+m)) : rev v (pos p k.val)=(τ.symm (σ k)).val := by
    have ha:=each_iff.mp hv _ (τ.symm (σ k)).isLt
    rw [Bool.and_eq_true] at ha
    have hu := ha.2
    rw [←he,Equiv.apply_symm_apply,hp] at hu
    exact beq_iff_eq.mp hu
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,highlight,hits]
  constructor
  · intro hl
    have heq : r+(i.val-r)=i.val := by omega
    exact ⟨⟨i.val-r,by omega⟩,by simp only [heq,inv]⟩
  · rintro ⟨j,h⟩
    rw [←rightVal r j,inv (Fin.natAdd r j)] at h
    have hh := σ.injective (τ.symm.injective (Fin.ext h))
    rw [hh,rightVal]
    omega

def foot (side : Bool) (x : Fin (r+(m+m))→V) : Fin m→V :=
  if side then last m (last r x) else first m (last r x)

def strip (a : Matrix) (d r m : ℕ) (side : Bool) : Matrix := fun i j=>
  a (pos d (if side && decide (r≤i) then i+m else i))
    (pos d (if side && decide (r≤j) then j+m else j))

theorem strip_fits (side : Bool) (x : Fin (r+(m+m))→V) (hx : Fits G x a)
    (σ : Sym (r+(m+m))) (hs : ∀ i,(σ i).val=pos d i.val) :
    Fits G (Fin.append (first (m+m) (fun i=>x (σ i))) (foot side (fun i=>x (σ i))))
      (strip a d r m side) := by
  let loc : Fin (r+m)→Fin (r+(m+m)) :=
    Fin.append (fun i=>Fin.castAdd (m+m) i)
      (fun i=>Fin.natAdd r (if side then Fin.natAdd m i else Fin.castAdd m i))
  have hl (i : Fin (r+m)) :
      (loc i).val=(if side && decide (r≤i.val) then i.val+m else i.val) := by
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [loc,not_le_of_gt j.isLt]
    · intro j; cases side <;> simp [loc];omega
  have hk (i : Fin (r+m)) :
      Fin.append (first (m+m) (fun i=>x (σ i))) (foot side (fun i=>x (σ i))) i=x (σ (loc i)) := by
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [loc,first]
    · intro j; cases side <;> simp [loc,foot,first,last]
  intro i j
  rw [hk,hk,←hx,hs,hs,hl,hl]
  rfl

theorem certified_view {side : Bool} (hl : lifts r m d p e side=true)
    (hb : aligned (r+m) T a e v=true) {t : Palette} (hc : Colours (r+m) T t 0 T.size)
    {x : Fin r → V} {u : Fin m → V} (hx : Fits G (Fin.append x u) (strip a d r m side)) :
    badge t.labels G x u=tone (r+m) T t (link v) (highlight r m p v) := by
  simp only [lifts,Bool.and_eq_true,each_iff,beq_iff_eq] at hl
  obtain ⟨σ,hσ⟩:=testsPerm_sound hl.1
  obtain ⟨hh,τ,hτ,ha⟩:=resolve hb
  rw [hc _ (Nat.zero_le _) hh]
  unfold badge raw
  apply congrArg
  apply painted (σ.trans τ.symm)
  · intro i j
    rw [ha,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.apply_symm_apply,hσ,hσ,hl.2 i i.isLt,hl.2 j j.isLt]
    apply Bool.eq_iff_iff.mpr
    rw [adjacency_fits,←hx]
    simp only [strip,Bool.and_eq_true]
  · simp only [aligned,Bool.and_eq_true] at hb
    exact highlight_test hb.1.2 hσ hτ

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.highlight_test
#print axioms L128.Bound23.Price.Projection.strip_fits
#print axioms L128.Bound23.Price.Projection.certified_view
