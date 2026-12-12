import Projection.Request
import Even.Perms

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Stabilizers where
  perms : List ℕ
  start : Array ℕ
  data : Array ℕ

namespace Stabilizers
def all (b : Stabilizers) (h : ℕ) :=
  (b.data.extract (b.start[h]?.getD 0) (b.start[h+1]?.getD 0)).toList
def kept (r a p : ℕ) := each r fun i=>each r fun j=>
    edge a i j == edge a (atPos p i) (atPos p j)
def test (b : Stabilizers) (r : ℕ) (T : Book) (l u : ℕ) :=
  each (u-l) fun d=>let h:=l+d; let a:=T.get h
                    b.all h==b.perms.filter (kept r a)
def Verified (b : Stabilizers) (r : ℕ) (T : Book) (l u : ℕ) :=
  ∀ i,l≤i→i<u→b.all i=b.perms.filter (kept r (T.get i))

variable {r l n u : ℕ} {b : Stabilizers} {T : Book}

theorem tested (h : b.test r T l u=true) : b.Verified r T l u := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact beq_iff_eq.mp he

theorem Verified.append (h : b.Verified r T l n) (k : b.Verified r T n u) :
    b.Verified r T l u := by
  intro i hl hu
  rcases lt_or_ge i n with he|he
  · exact h i hl he
  · exact k i he hu

theorem stabilizer {a p : ℕ} {σ : Sym r} (h : ∀ i,(σ i).val = atPos p i.val)
    {x : Fin r→V} (hx : Fits G x (edge a)) :
    kept r a p=true ↔ Fits G (fun i=>x (σ i)) (edge a) := by
  simp only [kept,each_iff,beq_iff_eq]
  constructor
  · intro hm i j
    rw [←hx,h,h,hm i i.isLt j j.isLt]
  · intro hm i hi j hj
    have hu:=hm ⟨i,hi⟩ ⟨j,hj⟩
    rw [←hx,h,h] at hu
    exact Bool.eq_iff_iff.mpr hu
end Stabilizers

structure Context (r m : ℕ) where
  T : Book
  dec : ℕ→ℕ
  stab : Stabilizers
  free : List ℕ

structure Context.Valid {r m : ℕ} (a : Context r m) : Prop where
  root : Host.complete r a.stab.perms = true
  free : Host.complete m a.free = true
  exact : a.stab.Verified r a.T 0 a.T.size
  recovers : ∀ i < a.T.size,a.dec (score r (edge (a.T.get i)))=i

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Stabilizers.tested
#print axioms L128.Bound23.Price.Projection.Stabilizers.Verified.append
#print axioms L128.Bound23.Price.Projection.Stabilizers.stabilizer
