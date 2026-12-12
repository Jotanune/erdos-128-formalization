import Price.Distribution
import Price.Coordinate
import Universal.Branches

/- Corrected two-anchor rules. The two inputs to the PSD block are
   collinear signature measures. Only the first two free positions are
   used for the density correction. A six-root action has a single scalar
   multiplier, represented as a block of dimension one. -/
namespace L128.Bound23.Operator
open Universal Erdos128 Host Host.Plain Flags PSD Price
set_option maxHeartbeats 1300000
abbrev target : ℚ := 23/1000

structure Base where
  address : ℕ
  edges : ℕ
  dim : ℕ
  index : Packed
  plus : Packed
  g : ℕ
  q : Packed

structure Part where
  root : ℕ
  a : ℚ
  X : Packed
  J : Packed
  V : Packed

def Base.n (f : Base) := arity f.address
def Base.field (f : Base) : Field := ⟨f.n,f.edges,f.dim,f.g,f.index,f.plus,.one⟩
def Base.id (f : Base) (x : ℕ) := f.index.read x
def Base.which (f : Base) (x : ℕ) := if f.n = 6 then 0 else f.id x
def Base.width (f : Base) := if f.n = 6 then 1 else f.dim
def Base.form (f : Base) (c : Part) : Form := ⟨f.width,f.q,c.X,c.J,c.V⟩
def Base.test (f : Base) : Bool :=
  decide (f.address < 45 ∧ 0 < f.g ∧ 0 < f.dim ∧ key f.address = head (edge f.edges) f.n) &&
  pass (edge f.edges) f.n &&
  each (2^f.n) fun x => decide (f.id x < f.dim ∧ f.plus.read (f.id x) ≤ 2*f.g)

def Base.light (f : Base) : ℚ := if f.n = 6 then 2*target else 13*target/6
def Base.heavy (f : Base) : ℚ := if f.n = 6 then 2*target else 7*target/3
def Base.amount (f : Base) (x : ℕ) : ℚ := f.plus.read (f.id x) / (2*(f.g:ℚ))
def Base.dev (f : Base) (x : ℕ) : ℚ := 2*f.amount x-1

def Part.fee (c : Part) (f : Base) (x : ℕ) : ℚ :=
  if c.root = 0 then 4*target + f.heavy * f.dev x
  else
    let m := if x.testBit (c.root-1) then f.amount x else 0
    2*target*(2*c.a - (1-2*m)*c.a^2)

def Part.test (c : Part) (f : Base) : Bool := decide (c.root ≤ f.n)

variable {f : Base} {c : Part}

theorem shape (f : Base) : f.n = 4 ∨ f.n = 6 := by
  unfold Base.n arity;split <;> simp
theorem width_pos (hf : f.test = true) : 0 < f.width := by
  simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq] at hf
  unfold Base.width;split <;> first | decide | exact hf.1.1.2.2.1
theorem arity_le (f : Base) : f.n ≤ 6 := by rcases shape f with h|h <;> omega
theorem rate (f : Base) : (f.light:ℝ) ≤ 13*(23/1000)/6 ∧ (f.heavy:ℝ) ≤ 7*(23/1000)/3 := by
  unfold Base.light Base.heavy
  split_ifs <;> norm_num [target]
theorem mask_bounds (hf : f.test = true) {x : ℕ} (hx : x < 2^f.n) :
    f.which x < f.width ∧ 0 ≤ (f.amount x:ℝ) ∧ (f.amount x:ℝ) ≤ 1 := by
  simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq,each_iff] at hf
  have hh := hf.2 x hx
  have hg : 0 < (f.g:ℝ) := by exact_mod_cast hf.1.1.2.1
  refine ⟨?_,?_⟩
  · unfold Base.which Base.width
    split_ifs <;> first | decide | exact hh.1
  · simp only [Base.amount,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hh.2)⟩

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {w : V → ℝ}
def rootWord (f : Base) (G : SimpleGraph V) (r : ℕ → V) (v : V) :=
  rootMask f.n G r v
def unit (f : Base) (G : SimpleGraph V) (r : ℕ → V) (v : V) := (f.amount (rootWord f G r v):ℝ)
def index (f : Base) (G : SimpleGraph V) (r : ℕ → V) (v : V) := f.which (rootWord f G r v)
def ell (f : Base) (c : Part) (G : SimpleGraph V) (r : ℕ → V) (v : V) :=
  (c.fee f (rootWord f G r v):ℝ)

theorem word {V : Type*} (f : Base) (G : SimpleGraph V) (r : ℕ → V) (v : V) :
    rootWord f G r v = col (fun i _ => decide (G.Adj (r i) v)) 0 f.n :=
  signature (arity_le f) (by intro i _;simp)

theorem mask_lt (f : Base) (G : SimpleGraph V) (r : ℕ → V) (v : V) :
    rootWord f G r v < 2^f.n := by rw [word];exact col_bound _ _ _

theorem bit {i : ℕ} (f : Base) (G : SimpleGraph V) (r : ℕ → V) (v : V) (hi : i < f.n) :
    (rootWord f G r v).testBit i = true ↔ G.Adj (r i) v := by
  rw [word,col_bit hi,decide_eq_true_iff]

variable [Fintype V]
theorem bought (hf : f.test = true) (hw : Normalized w) (r : ℕ → V) :
    Subweight w (purchased w (unit f G r)) := by
  intro v
  obtain ⟨_,hl,hu⟩ := mask_bounds hf (mask_lt f G r v)
  exact ⟨mul_nonneg (hw.1 v) hl,mul_le_of_le_one_right (hw.1 v) hu⟩

theorem mean_dev (hw : Normalized w) (f : Base) (G : SimpleGraph V) (r : ℕ → V) :
    lawMean w (fun v => (f.dev (rootWord f G r v):ℝ)) =
    imbalance (purchased w (unit f G r)) := by
  rw [← excess_average hw]
  simp only [Base.dev,excess,unit,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat]
  rfl

theorem branch (hf : f.test = true) (hc : c.test f = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000)) (r : ℕ → V) :
    let P := purchased w (unit f G r)
    Universal.Price.Branches (23/1000) (density G w) (lawMean w (ell f c G r)) f.light
      (imbalance P) (2*energy G P) := by
  let P := purchased w (unit f G r)
  have hp := bought (G:=G) hf hw r
  by_cases h : c.root = 0
  · have H : lawMean w (ell f c G r) =
        4*(23/1000)+(f.heavy:ℝ)*imbalance P := by
      unfold ell
      simp only [Part.fee,h,if_true,Rat.cast_add,Rat.cast_mul,
        lawMean_add,lawMean_smul,mean_dev hw,lawMean_const hw]
      norm_num [P,target]
    rw [H]
    exact Universal.Price.unmarked tf hw ce le_rfl hp (balance_mass P) (rate f).1 (rate f).2
  · rw [Part.test,decide_eq_true_eq] at hc
    have hc' : c.root-1 < f.n := by omega
    have H : lawMean w (ell f c G r) = Universal.Price.mark (23/1000)
        (weightedDegree G P (r (c.root-1))) c.a := by
      have hh : ell f c G r = fun v => (2:ℝ)*(23/1000)*
          (2*c.a - (1-2*marked G (unit f G r) (r (c.root-1)) v)*(c.a:ℝ)^2) := by
        funext v
        simp only [ell,Part.fee,h,if_false,bit _ _ _ _ hc',marked,unit]
        split_ifs <;> norm_num [target]
      rw [hh]
      simp only [lawMean_add,lawMean_sub,lawMean_smul,mean_right,
        lawMean_const hw,mark_average,Universal.Price.mark,P]
    rw [H]
    exact Universal.Price.root_marked tf hw ce le_rfl hp (balance_mass P) (rate f).1 _ _

end
end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.branch
