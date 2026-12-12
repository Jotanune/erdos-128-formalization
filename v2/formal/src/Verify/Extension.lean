import Verify.Host
import Mathlib.Data.Nat.Bitwise

/-! No assumption of injectivity for the sampled vertices. The permutations
act on sampling positions. A rejected extension supplies an actual triangle. -/
namespace L128.Host
open Erdos128
open scoped Classical
universe u

def Realizes {V : Type u} {n : Nat} (G : SimpleGraph V) (S : Set V)
    (x : Fin n → V) (g : Nat) : Prop :=
  (∀ i, color g i.val = true ↔ x i ∈ S) ∧
  ∀ i j, edge g i.val j.val = true ↔ G.Adj (x i) (x j)

def Covers (multi : Bool) (n : Nat) (a : Book) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (S : Set V), TriangleFree G →
    (multi = false → S = ∅) → ∀ x : Fin n → V,
    ∃ j < a.size, ∃ σ : Equiv.Perm (Fin n), Realizes G S (fun i => x (σ i)) (a.get j)

theorem initial (multi : Bool) : Covers.{u} multi 0 ⟨1,0⟩ := by
  intro V G S _ _ x
  exact ⟨0,Nat.zero_lt_one,Equiv.refl _,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem mask_exists {n : Nat} (f : Fin n → Bool) :
    ∃ m < 2^n, ∀ i, m.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih (fun i => f i.succ)
    refine ⟨Nat.bit (f 0) m,?_,?_⟩
    · rw [pow_succ]
      cases f 0 <;> simp only [Nat.bit_true,Nat.bit_false] <;> omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Nat.testBit_bit_zero _ _
      · rw [Fin.val_succ,Nat.testBit_bit_succ,he]

theorem perm_valid {k d : Nat} (h : permutation k d = true) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, (σ i).val = atPos d i.val := by
  simp only [permutation,each_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let f : Fin k → Fin k := fun i => ⟨atPos d i.val,(h i i.isLt).1⟩
  have hf : Function.Injective f := by
    intro i j he
    have hu : atPos d i.val = atPos d j.val := congrArg Fin.val he
    apply Fin.ext
    rw [← (h i i.isLt).2,hu,(h j j.isLt).2]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun _ => rfl⟩

def raisePerm {n : Nat} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

variable {V : Type u} {n g m d : Nat} {G : SimpleGraph V} {S : Set V}
    {x : Fin n → V} {v : V} {c : Bool}

theorem no_triangle (tf : TriangleFree G) (hx : Realizes G S x g)
    (hm : ∀ i, m.testBit i.val = true ↔ G.Adj v (x i))
    (hf : refuted n g m d = true) : False := by
  simp only [refuted,Bool.and_eq_true,decide_eq_true_eq] at hf
  let i : Fin n := ⟨atPos d 0,hf.1.1.1.1⟩
  let j : Fin n := ⟨atPos d 1,hf.1.1.1.2⟩
  exact tf v (x i) (x j) ((hm i).mp hf.1.1.2) ((hx.2 i j).mp hf.2)
    (G.symm ((hm j).mp hf.1.2))

theorem extend_edge (hx : Realizes G S x g)
    (hm : ∀ i, m.testBit i.val = true ↔ G.Adj v (x i)) (i j : Fin (n+1)) :
    extendEdge g m i.val j.val = true ↔
      G.Adj (Fin.cons (α := fun _ => V) v x i) (Fin.cons (α := fun _ => V) v x j) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp [extendEdge]
    · simpa only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,extendEdge] using hm l
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,extendEdge]
      rw [G.adj_comm]
      exact hm k
    · simpa only [Fin.cons_succ,Fin.val_succ,extendEdge] using hx.2 k l

theorem extend_color (hx : Realizes G S x g) (ht : c = true ↔ v ∈ S)
    (i : Fin (n+1)) : extendColor g c i.val = true ↔ Fin.cons (α := fun _ => V) v x i ∈ S := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa only [Fin.cons_zero,Fin.val_zero,extendColor] using ht
  · simpa only [Fin.cons_succ,Fin.val_succ,extendColor] using hx.1 k

theorem use_entry {b : Book} (tf : TriangleFree G) (hx : Realizes G S x g)
    (hm : ∀ i, m.testBit i.val = true ↔ G.Adj v (x i)) (ht : c = true ↔ v ∈ S)
    (he : entry n g m c b d = true) :
    ∃ j < b.size, ∃ τ : Equiv.Perm (Fin (n+1)),
      Realizes G S (fun i => Fin.cons (α := fun _ => V) v x (τ i)) (b.get j) := by
  unfold entry at he
  split_ifs at he
  · exact (no_triangle tf hx hm he).elim
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨τ,hτ⟩ := perm_valid he.1.2
  have h := he.2
  simp only [matchesExtension,each_iff,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨index d,he.1.1,τ,?_,?_⟩
  · intro i
    rw [(h i i.isLt).1,← hτ i]
    exact extend_color hx ht _
  · intro i j
    rw [(h i i.isLt).2 j j.isLt,← hτ i,← hτ j]
    exact extend_edge hx hm _ _

theorem advance {multi : Bool} {a b : Book} {ws : List Nat}
    (ha : Covers.{u} multi n a) (hc : check multi n a b ws = true) :
    Covers.{u} multi (n+1) b := by
  intro V G S tf hS x
  obtain ⟨j,hj,σ,hx⟩ := ha G S tf hS (fun i => x i.succ)
  let y (i : Fin n) := x (σ i).succ
  let c := decide (x 0 ∈ S)
  have hc' : multi = false → c = false := by
    intro ht
    simp [c,hS ht]
  obtain ⟨m,hm,hme⟩ := mask_exists (n := n) (fun i => decide (G.Adj (x 0) (y i)))
  have he (i : Fin n) : m.testBit i.val = true ↔ G.Adj (x 0) (y i) := by
    rw [hme,decide_eq_true_eq]
  obtain ⟨d,hd⟩ := check_get hc hj hm hc'
  obtain ⟨k,hk,τ,hτ⟩ := use_entry tf hx he (show c = true ↔ x 0 ∈ S by simp [c]) hd
  refine ⟨k,hk,τ.trans (raisePerm σ),?_⟩
  have hxt (i : Fin (n+1)) : x (raisePerm σ i) = Fin.cons (α := fun _ => V) (x 0) y i := by
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [raisePerm,y]
  simp only [Equiv.trans_apply,hxt]
  exact hτ

end L128.Host
#print axioms L128.Host.advance
