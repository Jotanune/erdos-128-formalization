import Projection.Fingerprint

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


def edgeW (g i j : ℕ) := g.testBit (10*i+j)
abbrev Family := Array ℕ
def graph (b : Family) (i : ℕ) : Matrix := edgeW (b[i]?.getD 0)

def Complete (n : ℕ) (b : Family) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V), TriangleFree G → ∀ x : Fin n→V,
   ∃ i < b.size, ∃ σ : Equiv.Perm (Fin n), Fits G (fun j=>x (σ j)) (graph b i)

def Wide (a : Matrix) (m : ℕ) : Matrix
  | 0,0 => false
  | i+1,0 => m.testBit i
  | 0,j+1 => m.testBit j
  | i+1,j+1 => a i j

def pos (d i : ℕ) := (d >>> (16+4*i))%16
def rev (d i : ℕ) := (d >>> (56+4*i))%16
def link (d : ℕ) := d%65536

def testsPerm (n d : ℕ) : Bool :=
  each n fun i=>decide (pos d i<n) && (rev d (pos d i)==i)

def hole (n : ℕ) (a : Matrix) (m d : ℕ) : Bool :=
  decide (pos d 0 < n) && decide (pos d 1 < n) &&
    m.testBit (pos d 0) && m.testBit (pos d 1) && a (pos d 0) (pos d 1)

def extendTest (n : ℕ) (a : Matrix) (m : ℕ) (b : Family) (d : ℕ) : Bool :=
  if link d = 16383 then hole n a m d else
  decide (link d < b.size) && testsPerm (n+1) d &&
    each (n+1) fun i=>each (n+1) fun j=>
      graph b (link d) i j == Wide a m (pos d i) (pos d j)

theorem testsPerm_sound {n d : ℕ} (h : testsPerm n d=true) :
    ∃ σ : Equiv.Perm (Fin n),∀ i,(σ i).val = pos d i.val := by
  simp only [testsPerm,each_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let f : Fin n→Fin n := fun i=>⟨pos d i.val,(h i i.isLt).1⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hu : pos d i.val=pos d j.val := congrArg Fin.val hij
    apply Fin.ext
    rw [←(h i i.isLt).2,hu,(h j j.isLt).2]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun _=>rfl⟩

variable {n m d : ℕ} {a : Matrix} {v : V} {x : Fin n→V}
variable {b c : Family}

theorem extendFits (ha : Fits G x a) (hm : ∀ i,m.testBit i.val=true ↔ G.Adj v (x i)) :
    Fits G (Fin.cons (α:=fun _=>V) v x) (Wide a m) := by
  intro i j
  refine Fin.cases ?_ (fun u=>?_) i
  · refine Fin.cases ?_ (fun z=>?_) j
    · simp [Wide]
    · simpa only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,Wide] using hm z
  · refine Fin.cases ?_ (fun z=>?_) j
    · simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,Wide]
      rw [G.adj_comm]
      exact hm u
    · simp only [Fin.cons_succ,Fin.val_succ,Wide]
      exact ha u z

theorem extend_ok (tf : TriangleFree G) (ha : Fits G x a)
    (hm : ∀ i,m.testBit i.val=true ↔ G.Adj v (x i)) (he : extendTest n a m b d = true) :
    ∃ i < b.size, ∃ σ : Equiv.Perm (Fin (n+1)),
      Fits G (fun j=>Fin.cons (α:=fun _=>V) v x (σ j)) (graph b i) := by
  unfold extendTest at he
  split_ifs at he
  · simp only [hole,Bool.and_eq_true,decide_eq_true_eq] at he
    let i : Fin n := ⟨pos d 0,he.1.1.1.1⟩
    let j : Fin n := ⟨pos d 1,he.1.1.1.2⟩
    exact (tf v (x i) (x j) ((hm i).mp he.1.1.2) ((ha i j).mp he.2)
      (G.symm ((hm j).mp he.1.2))).elim
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨σ,hσ⟩:=testsPerm_sound he.1.2
  have h := he.2
  simp only [each_iff,beq_iff_eq] at h
  refine ⟨link d,he.1.1,σ,?_⟩
  intro i j
  rw [h i i.isLt j j.isLt,←hσ i,←hσ j]
  exact extendFits ha hm _ _

def Covered (n : ℕ) (b c : Family) (l u : ℕ) :=
  ∀ i,l ≤ i → i < u → ∀ m < 2^n,∃ d,extendTest n (graph b i) m c d=true

theorem Covered.append {l u r : ℕ} (h : Covered n b c l u) (k : Covered n b c u r) :
    Covered n b c l r := by
  intro i hl hu
  rcases lt_or_ge i u with h'|h'
  · exact h i hl h'
  · exact k i h' hu

def slice (n : ℕ) (b c : Family) (l u : ℕ) (ds : Array ℕ) : Bool :=
  each (u-l) fun i=>each (2^n) fun m=>
    extendTest n (graph b (l+i)) m c (ds[i*(2^n)+m]?.getD 0)

theorem slice_correct {l u : ℕ} {ds : Array ℕ} (h : slice n b c l u ds=true) :
    Covered n b c l u := by
  intro i hl hu m hm
  have h' := each_iff.mp (each_iff.mp h (i-l) (by omega)) m hm
  rw [Nat.add_sub_of_le hl] at h'
  exact ⟨_,h'⟩

theorem advance (hb : Complete.{u} n b) (hc : Covered n b c 0 b.size) :
    Complete.{u} (n+1) c := by
  intro V G tf x
  obtain ⟨j,hj,σ,hx⟩ := hb G tf (fun i=>x i.succ)
  let y (i : Fin n) := x (σ i).succ
  obtain ⟨m,hm,hme⟩:=mask_exists (n:=n) (fun i=>decide (G.Adj (x 0) (y i)))
  have he (i : Fin n) : m.testBit i.val = true ↔ G.Adj (x 0) (y i) := by
    rw [hme,decide_eq_true_eq]
  obtain ⟨d,hd⟩ := hc j (Nat.zero_le j) hj m hm
  obtain ⟨k,hk,τ,hτ⟩:=extend_ok tf hx he hd
  refine ⟨k,hk,τ.trans (raisePerm σ),?_⟩
  have hxt (i : Fin (n+1)) : x (raisePerm σ i)=Fin.cons (α:=fun _=>V) (x 0) y i := by
    refine Fin.cases ?_ (fun l=>?_) i <;> simp [raisePerm,y]
  intro i j
  simp only [Equiv.trans_apply,hxt]
  exact hτ i j

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.testsPerm_sound
#print axioms L128.Bound23.Price.Projection.extendFits
#print axioms L128.Bound23.Price.Projection.extend_ok
#print axioms L128.Bound23.Price.Projection.Covered.append
#print axioms L128.Bound23.Price.Projection.slice_correct
#print axioms L128.Bound23.Price.Projection.advance
