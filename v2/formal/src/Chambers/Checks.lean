import Chambers.Products
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 1500000

def letter : ℕ → Mon
  | 0 => o
  | 1 => h
  | 2 => m
  | 3 => a
  | 4 => q
  | _ => o

def Atom.word : Atom → Mon
  | .mass i j => (letter i).times (letter j)
  | .internal => p
  | .between => j
  | .reserve => k
  | .fresh => t

def Term.poly (r : Term) : Poly :=
  let v := r.a.word.times r.b.word
  [(r.l,v),(r.h-r.l,v.times t)]

def Ticket.poly (f : Ticket) : Poly := f.table.flatMap Term.poly

def doubles : List Mon → List Mon
  | [] => []
  | v::vs => ((v::vs).map (fun u => v.times u)) ++ doubles vs

def basis (n : ℕ) (wide : Bool) : List Mon :=
  let z := (List.range n).map letter
  let f := doubles z ++ (z.map fun v => t.times v) ++ [p,j,k]
  if wide then f ++ ((f.filter fun v => v.m == 0).map fun v => x.times v)
  else f

def numbered (w : List Mon) (offset : ℕ := 0) : Columns :=
  (w.zipIdx offset).map Prod.swap

structure Block where
  code : ℕ
  dim : ℕ
  rows : List Factor
  deriving Inhabited

def Block.columns (r : Block) : Columns :=
  if r.code < 2 then
    numbered (basis (if r.dim == 17 || r.dim == 29 then 4 else 5) (decide (23 < r.dim)))
  else numbered ((List.range r.dim).map letter)

def Block.term (r : Block) (s : Shape) (i : ℕ) : Poly :=
  if r.rows.isEmpty then []
  else if r.code < 26 then
    mult (rate s i r.code) (gram r.rows r.columns r.columns)
  else
    let e := decide (28 ≤ r.code)
    if isHeavy i e then
      let n := r.dim/2
      let w := (List.range n).map letter
      paired e (r.code%2 == 1) r.rows (numbered w) (numbered w n)
    else []

variable {z : State} {s : Shape} {i : ℕ}

theorem Block.term_ok (b : Feasible s z i) (r : Block) :
    0 ≤ val z (r.term s i) := by
  unfold term
  split
  · simp
  split
  · rw [val_mult];exact mul_nonneg (rate_ok b _) (gram_ok _ _)
  · dsimp only
    split
    next he => exact paired_ok b _ _ he _ _ _
    · simp

def assemble (s : Shape) (i : ℕ) (rs : List Block) : Poly :=
  let raw := rs.flatMap fun r => r.term s i
  if i = 1 then compress raw else raw

theorem assemble_ok (b : Feasible s z i) (rs : List Block) :
    0 ≤ val z (assemble s i rs) := by
  suffices hh : 0 ≤ val z (rs.flatMap fun r => r.term s i) by
    unfold assemble
    dsimp only
    split
    next hi => rwa [val_compress (b.match_quota hi)]
    · exact hh
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,val_append]
    exact add_nonneg (r.term_ok b) ih

structure Evidence where
  matrices : ℕ → List Block
  bound : List Witness
  deriving Inhabited

def Evidence.test (c : Evidence) (f : Ticket) : Bool :=
  ((List.range 3).all fun i => comparePoly (assemble f.shape i (c.matrices i)) (bill c.bound i))
  && comparePoly (envelope c.bound) f.poly

def Sound (f : Ticket) : Prop :=
  ∀ {z : State} {i : ℕ}, Feasible f.shape z i → 0 ≤ val z f.poly

theorem Evidence.correct (c : Evidence) (f : Ticket) (hf : c.test f = true) :
    Sound f := by
  intro z i b
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hf
  have eq := comparePoly_ok z (hf.1 i (by have := b.zone;omega))
  have env := comparePoly_ok z hf.2
  rw [← env]
  refine le_trans ?_ (envelope_ok b.toBounds c.bound i)
  rw [← eq]
  exact mul_nonneg (by norm_num) (assemble_ok b _)

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.Evidence.correct
