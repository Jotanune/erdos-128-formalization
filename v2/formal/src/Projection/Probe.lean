import Projection.Bill

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Rotation where
  d : ℕ
  f : ℕ
  g : ℕ

def Rotation.valid (r m : ℕ) (z : Rotation) :=
  permutation r z.d && permutation m z.f && permutation m z.g

def flagTest (r m : ℕ) (a : Matrix) (R S : ℕ→ℕ) (u : ℕ) :=
  (each m fun j=>each r fun i=>atomBit r u i j==a (R i) (S j)) &&
  (each m fun i=>each m fun j=>localBit r m u i j==a (S i) (S j))

def probe (r m : ℕ) (T : Book) (a : Matrix) (k : ℕ) (z : Rotation) (p : Packet) :=
  let R:=fun i=>pos k (atPos z.d i)
  let S:=fun i=>pos k (r+atPos z.f i)
  let U:=fun i=>pos k (r+(m+atPos z.g i))
  let t:=T.get p.h
  decide (p.h<T.size) && p.cross==(if m=1 then a (S 0) (U 0) else false) &&
    (each r fun i=>each r fun j=>edge t i j==a (R i) (R j)) &&
    flagTest r m a R S p.a && flagTest r m a R U p.b

variable {n r m k d : ℕ} {a : Matrix} {T : Book} {p : Packet}
variable {R S : ℕ→ℕ} {z : Rotation} {x : Fin n→V}

theorem probed_flag (h : flagTest r m a R S d=true) (hx : Fits G x a)
    (X : Fin r → Fin n) (Y : Fin m → Fin n)
    (hX : ∀ i,(X i).val = R i.val) (hY : ∀ i,(Y i).val = S i.val) :
    Flag G (fun i=>x (X i)) (fun j=>x (Y j)) d := by
  simp only [flagTest,Bool.and_eq_true,beq_iff_eq,each_iff] at h
  constructor
  · intro i j
    rw [←hx,hX,hY,h.1 j j.isLt i i.isLt]
  · intro i j
    rw [←hx,hY,hY,h.2 i i.isLt j j.isLt]

theorem probed {x : Fin (r+(m+m))→V} (h : probe r m T a k z p=true)
    (hx : Fits G x a) (σ : Sym (r+(m+m))) (hs : ∀ i,(σ i).val = pos k i.val)
    {w : Three r m m} (hd : ∀ i,(w.1 i).val = atPos z.d i.val)
    (hf : ∀ i,(w.2.1 i).val = atPos z.f i.val)
    (hg : ∀ i,(w.2.2 i).val = atPos z.g i.val) :
    let y:=fun i=>x (σ (blocks w i))
    Face T G (first (m+m) y) (foot false y) (foot true y) p := by
  simp only [probe,Bool.and_eq_true,beq_iff_eq,each_iff,decide_eq_true_eq] at h
  let X:=fun i=>σ (Fin.castAdd (m+m) (w.1 i))
  let Y:=fun i=>σ (Fin.natAdd r (Fin.castAdd m (w.2.1 i)))
  let Z:=fun i=>σ (Fin.natAdd r (Fin.natAdd m (w.2.2 i)))
  have hX (i) : (X i).val=pos k (atPos z.d i.val) := by dsimp only [X];rw [hs,leftVal,hd]
  have hY (i) : (Y i).val=pos k (r+atPos z.f i.val) := by dsimp only [Y];rw [hs,rightVal,leftVal,hf]
  have hZ (i) : (Z i).val=pos k (r+(m+atPos z.g i.val)) := by dsimp only [Z];rw [hs,rightVal,rightVal,hg]
  dsimp only
  unfold foot first last
  simp only [blocks,join_left,join_right,Bool.false_eq_true,↓reduceIte]
  refine ⟨h.1.1.1.1,?_,probed_flag h.1.2 hx X Y hX hY,probed_flag h.2 hx X Z hX hZ,?_⟩
  · intro i j
    rw [←hx,hs,hs,leftVal,leftVal,hd,hd,h.1.1.2 i i.isLt j j.isLt]
  · rw [h.1.1.1.2]
    by_cases hm:m=1
    · rw [crossing,dif_pos hm,if_pos hm]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,←hx,hs,hs,rightVal,rightVal,leftVal,rightVal,hf,hg]
    · simp [crossing,hm]

theorem probe_fee {u : Context r m} (hu : u.Valid) (q : Fee)
    {x : Fin (r+(m+m))→V} (hx : Fits G x a) (σ : Sym (r+(m+m)))
    (hs : ∀ i,(σ i).val = pos k i.val)
    (hv : z.valid r m=true) (h : probe r m u.T a k z p=true) :
    amount u q p=grouped r m m (invoice r m u.T u.dec G q) (fun i=>x (σ i)) := by
  simp only [Rotation.valid,Bool.and_eq_true] at hv
  obtain ⟨d,hd⟩:=perm_valid hv.1.1
  obtain ⟨f,hf⟩:=perm_valid hv.1.2
  obtain ⟨g,hg⟩:=perm_valid hv.2
  have he:=probed h hx σ hs (w:=(d,f,g)) hd hf hg
  rw [←grouped_fixed _ _ (d,f,g)]
  exact (grouped_invoice hu q he).symm

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.probed_flag
#print axioms L128.Bound23.Price.Projection.probed
#print axioms L128.Bound23.Price.Projection.probe_fee
