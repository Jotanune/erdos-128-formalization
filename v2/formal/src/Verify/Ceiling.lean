import Verify.Host
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact signed ceilings, entrywise addition and exclusion by a strictly
negative array. The given table of ceilings is data, never an assertion
that the underlying operators or their rounded contributions are valid. -/
namespace L128.Ceiling
open Host

structure Line where
  word : Nat
  margin : Nat
  witness : Nat

structure Panel where
  nodes : Nat
  hosts : Nat
  bits : Nat
  scale : Nat
  line : Nat → Line

def pivot (p : Panel) := 2^(p.bits-1)
def raw (p : Panel) (i j : Nat) : Nat := ((p.line i).word >>> (p.bits*j)) % (2^p.bits)
def numerator (p : Panel) (i j : Nat) : ℤ := (raw p i j:ℤ) - pivot p

def validLine (p : Panel) (i : Nat) : Bool :=
  let v := p.line i
  decide (0 < v.margin) && decide (v.witness < p.hosts) &&
    (raw p i v.witness + v.margin == pivot p) &&
    each p.hosts (fun j => decide (raw p i j + v.margin ≤ pivot p))

def check (p : Panel) : Bool :=
  decide (0 < p.scale ∧ 0 < p.bits ∧ 0 < p.nodes ∧ 0 < p.hosts) &&
    each p.nodes (validLine p)

/-- The supplied integer is the least upper multiple for a signed fraction. -/
def rounded (s d : Nat) (a u : ℤ) : Bool :=
  decide (0 < d ∧ (u-1)*d < a*s ∧ a*s ≤ u*d)

noncomputable section
variable {p : Panel} {i j : Nat} {s d : Nat} {a u : ℤ}

theorem exact_peak (hc : check p = true) (hi : i < p.nodes) :
    0 < (p.line i).margin ∧ (p.line i).witness < p.hosts ∧
    numerator p i (p.line i).witness = -((p.line i).margin:ℤ) ∧
    ∀ j < p.hosts, numerator p i j ≤ -((p.line i).margin:ℤ) := by
  rw [check,Bool.and_eq_true] at hc
  have h := each_iff.mp hc.2 i hi
  simp only [validLine,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,each_iff] at h
  obtain ⟨⟨⟨ha,hb⟩,he⟩,hd⟩ := h
  refine ⟨ha,hb,?_,?_⟩
  · unfold numerator
    omega
  · intro j hj
    have := hd j hj
    unfold numerator
    omega

theorem scale_pos (hc : check p = true) : 0 < (p.scale:ℝ) := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp := hc.1.1
  exact_mod_cast hp

theorem negative (hc : check p = true) (hi : i < p.nodes) (hj : j < p.hosts) :
    (numerator p i j:ℝ) ≤ -1 := by
  obtain ⟨ha,_,_,hh⟩ := exact_peak hc hi
  have hz : numerator p i j ≤ -1 := by have := hh j hj; omega
  exact_mod_cast hz

theorem sound (hr : rounded s d a u = true) :
    (u:ℝ)-1 < (s:ℝ)*((a:ℝ)/d) ∧ (s:ℝ)*((a:ℝ)/d) ≤ u := by
  unfold rounded at hr
  rw [decide_eq_true_eq] at hr
  obtain ⟨hd,h₁,h₂⟩ := hr
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [← mul_div_assoc,lt_div_iff₀ hp,div_le_iff₀ hp,mul_comm (s:ℝ)]
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

/-- Rounding is upward separately on every summand, including negative
ones. Any additional slack in the table has to be proved nonnegative. -/
theorem recombine {ι : Type*} (T : Finset ι) (D : ι → Nat) (A U : ι → ℤ)
    (hr : ∀ t ∈ T, rounded s (D t) (A t) (U t) = true)
    (hu : ∑ t ∈ T, U t ≤ u) :
    (s:ℝ)*(∑ t ∈ T, (A t:ℝ)/D t) ≤ u := by
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun t ht => (sound (hr t ht)).2))
  exact_mod_cast hu

def total (p : Panel) (P f : Nat → Nat → ℝ) :=
  ∑ i ∈ Finset.range p.nodes, ∑ j ∈ Finset.range p.hosts, P i j*f i j

def mass (p : Panel) (P : Nat → Nat → ℝ) :=
  ∑ i ∈ Finset.range p.nodes, ∑ j ∈ Finset.range p.hosts, P i j

def Dominates (p : Panel) (f : Nat → Nat → ℝ) : Prop :=
  ∀ i < p.nodes, ∀ j < p.hosts, (p.scale:ℝ)*f i j ≤ numerator p i j

theorem bound (hc : check p = true) {P f : Nat → Nat → ℝ}
    (hn : ∀ i < p.nodes, ∀ j < p.hosts, 0 ≤ P i j)
    (hf : Dominates p f) :
    (p.scale:ℝ)*total p P f ≤ -mass p P := by
  unfold total mass
  simp only [Finset.mul_sum,Finset.sum_neg_distrib.symm]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have he := (hf _ hi' _ hj').trans (negative hc hi' hj')
  linarith only [mul_le_mul_of_nonneg_left he (hn _ hi' _ hj')]

theorem exclude (hc : check p = true) {P f : Nat → Nat → ℝ}
    (hn : ∀ i < p.nodes, ∀ j < p.hosts, 0 ≤ P i j) (hm : mass p P = 1)
    (hf : Dominates p f) : total p P f < 0 := by
  have h := bound hc hn hf
  rw [hm] at h
  apply lt_of_mul_lt_mul_left _ (scale_pos hc).le
  linarith only [h]

end
end L128.Ceiling
#print axioms L128.Ceiling.recombine
#print axioms L128.Ceiling.exclude
