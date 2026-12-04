import FiniteIID
import Lean.Elab.Tactic.Omega

set_option linter.unnecessarySeqFocus false
namespace HybridFiniteLift.Catalogue

def raw (n c : Nat) (i j : Fin n) : Bool := c.testBit (n*i.val+j.val)

def extend (n c s : Nat) (i j : Fin (n+1)) : Bool :=
  if hi : i.val<n then if hj : j.val<n then raw n c ⟨i.val,hi⟩ ⟨j.val,hj⟩ else s.testBit i.val
  else if j.val<n then s.testBit j.val else false

def pack : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun i => f i.succ))

theorem pack_lt (n : Nat) (f : Fin n → Bool) : pack n f < 2^n := by
  induction n with
  | zero => decide +revert
  | succ n ih =>
    have u := ih (fun i => f i.succ)
    simp only [pack, Nat.bit_val, Nat.pow_succ]
    cases f 0 <;> simp <;> omega

theorem pack_bit (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    (pack n f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · change (Nat.bit (f 0) (pack n (fun z => f z.succ))).testBit (j.val+1) = _
      rw [Nat.testBit_succ]
      have h (b : Bool) (m : Nat) : Nat.bit b m / 2 = m := by
        rw [Nat.bit_val]; cases b <;> simp <;> omega
      rw [h]
      exact ih _ j

def legal (n c s : Nat) : Prop :=
  ∀ i j : Fin n, s.testBit i.val = true → s.testBit j.val = true → raw n c i j = false
instance (n c s : Nat) : Decidable (legal n c s) := by unfold legal; infer_instance

/-- A transition word packs a destination index, followed by forward and inverse 3-bit maps. -/
def target (word : Nat) := word % 512
def direct (word : Nat) := (word / 512) % 16777216
def inverse (word : Nat) := word / 8589934592
def mapAt (n code : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((code >>> (3*i.val)) % 8) % (n+1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩

def good (n c s : Nat) (dst : Array Nat) (word : Nat) : Prop :=
  target word < dst.size ∧
  (∀ a, mapAt n (inverse word) (mapAt n (direct word) a) = a) ∧
  (∀ a, mapAt n (direct word) (mapAt n (inverse word) a) = a) ∧
  (∀ i j, extend n c s i j = raw (n+1) (dst.getD (target word) 0)
     (mapAt n (direct word) i) (mapAt n (direct word) j))
instance (n c s : Nat) (dst : Array Nat) (word : Nat) : Decidable (good n c s dst word) := by
  unfold good; infer_instance

def bankOK (n c : Nat) (dst program : Array Nat) : Prop :=
  ∀ s : Fin (2^n), legal n c s.val → good n c s.val dst (program.getD s.val 0)
instance (n c : Nat) (dst prog : Array Nat) : Decidable (bankOK n c dst prog) := by
  unfold bankOK; infer_instance

def Covers (n : Nat) (codes : Array Nat) : Prop :=
  ∀ g : TFGraph (Fin n), ∃ i : Fin codes.size, ∃ p : Equiv.Perm (Fin n),
    ∀ a b, g.edge a b = raw n (codes.getD i.val 0) (p a) (p b)

def lift {n : Nat} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (p.symm i).castSucc)
  left_inv := fun i => Fin.lastCases (by simp) (fun a => by simp) i
  right_inv := fun i => Fin.lastCases (by simp) (fun a => by simp) i

@[simp] theorem lift_last {n : Nat} (p : Equiv.Perm (Fin n)) :
    lift p (Fin.last n) = Fin.last n := by simp [lift]
@[simp] theorem lift_cast {n : Nat} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    lift p i.castSucc = (p i).castSucc := by simp [lift]

theorem induction_step {n : Nat} {src dst : Array Nat} (base : Covers n src)
    (tables : ∀ i : Fin src.size, ∃ program, bankOK n (src.getD i.val 0) dst program) :
    Covers (n+1) dst := by
  intro g
  obtain ⟨i,p,hg⟩ := base (induced g Fin.castSucc)
  let c := src.getD i.val 0
  have rawEq (a b : Fin n) : g.edge a.castSucc b.castSucc = raw n c (p a) (p b) := hg a b
  let sig := fun k : Fin n => g.edge (p.symm k).castSucc (Fin.last n)
  let s : Fin (2^n) := ⟨pack n sig, pack_lt n sig⟩
  have hsig (k : Fin n) : s.val.testBit k.val = g.edge (p.symm k).castSucc (Fin.last n) :=
    pack_bit n sig k
  have allowed : legal n c s.val := by
    intro a b ha hb
    have e := g.noTriangle (p.symm b).castSucc (Fin.last n) (p.symm a).castSucc
      ((hsig b).symm.trans hb) ((g.symm _ _).trans ((hsig a).symm.trans ha))
    simpa only [rawEq, Equiv.apply_symm_apply] using e
  have extended (a b : Fin (n+1)) : g.edge a b = extend n c s.val (lift p a) (lift p b) := by
    refine Fin.lastCases ?_ (fun u => ?_) a
    · refine Fin.lastCases ?_ (fun v => ?_) b
      · simp [extend, g.loopless]
      · simpa [extend, (p v).isLt, hsig] using g.symm (Fin.last n) v.castSucc
    · refine Fin.lastCases ?_ (fun v => ?_) b
      · simp [extend, (p u).isLt, hsig]
      · simpa [extend, (p u).isLt, (p v).isLt] using rawEq u v
  obtain ⟨program,hp⟩ := tables i
  let z := program.getD s.val 0
  obtain ⟨hz,hl,hr,he⟩ := hp s allowed
  let q : Equiv.Perm (Fin (n+1)) :=
    ⟨mapAt n (direct z), mapAt n (inverse z), hl, hr⟩
  refine ⟨⟨target z,hz⟩,(lift p).trans q,fun a b => ?_⟩
  exact (extended a b).trans (he (lift p a) (lift p b))

def matrixValid (n c : Nat) : Prop :=
  (∀ i j, raw n c i j = raw n c j i) ∧
  (∀ i, raw n c i i = false) ∧
  (∀ i j k, raw n c i j = true → raw n c j k = true → raw n c k i = false)
instance (n c : Nat) : Decidable (matrixValid n c) := by unfold matrixValid; infer_instance

def decode (n c : Nat) (h : matrixValid n c) : TFGraph (Fin n) :=
  ⟨raw n c,h.1,h.2.1,h.2.2⟩

end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.induction_step

