import Price.Dispatch

namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {f : Field} {q : Rule} {g d n : ℕ} {a : Bits}
variable {V : Type*} {G : SimpleGraph V} {r : ℕ → V} {u : Point} {σ : Equiv.Perm (Fin 8)}

def pattern (f : Field) := head (edge f.edges) f.roots

theorem gate (hp : pass (edge f.edges) f.roots = true)
    (hn : f.roots = n) (hs : sym a n)
    (he : ∀ i < n, ∀ j < n, G.Adj (r i) (r j) ↔ a i j = true) :
    f.matches G r ↔ head a n = pattern f := by
  rw [Field.matches,pattern,hn] 
  rw [hn] at hp
  simp only [same hs (pass_ok hp)]
  constructor
  · intro h i hi j hj
    exact Bool.eq_iff_iff.mpr ((he i hi j hj).symm.trans (h i hi j hj))
  · intro h i hi j hj
    rw [he i hi j hj,h i hi j hj]

def rootChoice (σ : Equiv.Perm (Fin 8)) (n : ℕ) (i : ℕ) :=
  σ ⟨i % n % 8,Nat.mod_lt _ (by decide)⟩

theorem chosen (hn : n ≤ 8) (hs : ∀ i, (σ i).val = atPos d i.val)
    (i : ℕ) (hi : i < n) (j : Fin 8) :
    (decoded g).Adj (rootChoice σ n i) (σ j) ↔ seen g d i j.val = true := by
  rw [rootChoice,seen_adj hs]
  simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (hi.trans_le hn)]

theorem choice_gate (hp : pass (edge f.edges) f.roots = true)
    (hn : f.roots = n) (hu : n ≤ 8)
    (hs : ∀ i, (σ i).val = atPos d i.val) :
    f.matches (decoded g) (rootChoice σ n) ↔ head (seen g d) n = pattern f := by
  apply gate hp hn (symmetric g d n)
  intro i hi j hj
  rw [show rootChoice σ n j = σ ⟨j%n%8,Nat.mod_lt _ (by decide)⟩ from rfl,chosen hu hs i hi]
  simp only [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt (hj.trans_le hu)]

theorem idx (hn : f.roots = n) (hu : n ≤ 6)
    (hs : ∀ i, (σ i).val = atPos d i.val) (j : Fin 8) :
    f.index (decoded g) (rootChoice σ n) (σ j) = f.idmap.read (col (seen g d) j.val n) := by
  rw [Field.index,hn,signature hu (fun i hi => chosen (by omega : n ≤ 8) hs i hi j)]

theorem mark (hn : f.roots = n) (hu : n ≤ 6) (hi : u.root-1 < n)
    (hs : ∀ i, (σ i).val = atPos d i.val) (j : Fin 8) :
    marked (decoded g) (portionBase f (decoded g) (rootChoice σ n)) (rootChoice σ n (u.root-1)) (σ j) =
       if (col (seen g d) j.val n).testBit (u.root-1) then
         f.frac (f.idmap.read (col (seen g d) j.val n)) else 0 := by
  simp only [marked,portionBase,idx hn hu hs,chosen (by omega : n ≤ 8) hs _ hi,col_bit hi]

def raw (f : Field) (s : Tile) (u : Point) : ℝ :=
  let p := f.frac (f.idmap.read s.x)
  let r := f.frac (f.idmap.read s.y)
  u.polarized (if s.xy then p*r else 0) (2*p-1) (2*r-1)
    (if s.x.testBit (u.root-1) then p else 0)
    (if s.y.testBit (u.root-1) then r else 0)

def charge (f : Field) (s : Tile) (u : Point) : ℝ :=
  let i := f.idmap.read s.z
  let j := f.idmap.read s.w
  let h := f.weighting
  h.mkQ i * h.mkQ j * raw f s u +
    u.tax*((h.firstM i j + ((2*f.frac (f.idmap.read s.x)-1)*(2*f.frac (f.idmap.read s.y)-1))*
      h.lastM i j)/2)

theorem obs (hn : f.roots = n) (hu : n ≤ 6) (hi : u.root-1 < n)
    (hs : ∀ i, (σ i).val = atPos d i.val)
    {i j : Fin 8} (h₁ : i.val = n) (h₂ : j.val = n+1) :
    u.observation (decoded g) (portionBase f (decoded g) (rootChoice σ n))
        (rootChoice σ n) (σ i,σ j) =
      raw f (tile (seen g d) n) u := by
  simp only [Point.observation,edgeMoment,excess,mark hn hu hi hs,seen_adj hs]
  simp only [portionBase,idx hn hu hs,h₁,h₂,raw,tile]

theorem test_fit (hu : u.accept = true) (hc : compatible u f = true)
    (hf : f.test = true) : u.root-1 < f.roots := by
  by_cases hh : u.root = 0
  · have := (Field.totals hf).2.1; omega
  · simp only [Point.accept,hh,if_false,Bool.and_eq_true,decide_eq_true_eq] at hu
    rcases Field.shape hf with ⟨hx,_⟩|hx
    · have := hu.2.1;omega
    · cases hw : f.weighting with
      | one =>
        simp only [Field.test,hw,Bool.and_eq_true,decide_eq_true_eq] at hf
        have := hf.2.1;omega
      | square v => simp [compatible,hw,hh] at hc
      | matrix v => simp [compatible,hw,hh] at hc

theorem same_eval (ht : q.test = true) (hc : Admissible q f)
    (hf : f.test = true) {F H : Point → ℝ} (t : ℝ)
    (he : ∀ u : Point, u.root-1 < f.roots → F u = H u) :
    q.eval t F = q.eval t H := by
  simp only [Rule.test,Bool.and_eq_true] at ht
  have hl := he _ (test_fit (Point.accepted ht.1.1.2) hc.1 hf)
  have hr := he _ (test_fit (Point.accepted ht.1.2) hc.2.1 hf)
  rw [Rule.eval,Rule.eval,hl,hr]
  cases h : q.inner with
  | none => rfl
  | some v =>
    obtain ⟨a,c,z⟩ := v
    have hm := ht.2
    rw [h] at hm
    simp only [Bool.and_eq_true] at hm
    simp only [he _ (test_fit (Point.accepted hm.2) (hc.2.2 _ _ _ h) hf)]

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.choice_gate
#print axioms L128.Bound23.Price.obs
