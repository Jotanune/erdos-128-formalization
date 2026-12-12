import Fork.Flow

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
open scoped Classical
set_option maxHeartbeats 1500000

def testOn (s : Stamp) (f : ℕ → Bool) :=
  each 16 fun i => !s.valid i || f i
def below (s : Stamp) (x y : Blend) :=
  testOn s fun i => decide (atI x.col i*(y.den:ℤ) ≤ atI y.col i*(x.den:ℤ))
def bounded (s : Stamp) (x : Blend) := below s (.fixed 0) x && below s x (.fixed 1)
def independent (s : Stamp) (x : Blend) :=
  testOn s fun i => testOn s fun j =>
    atI x.col i == 0 || atI x.col j == 0 || !separated i j
def root (j : ℕ) : Blend := ⟨1,pack 16 (fun i => if i.testBit j then 1 else 0)⟩

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {α : ℝ} {x y : Blend}
variable (h : Scene G w r s α)

theorem load_zero (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :
    load G w r (.fixed 0)=fun _ => 0 := by
  funext i
  simp [load,Blend.at_fixed (mask_lt G r i)]

theorem tot_root (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) {j : ℕ} (hj : j<4) :
    tot G w r (root j)=weightedDegree G w (r j) := by
  rw [tot,weightedDegree]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : G.Adj (r j) i <;>
    simp [load,root,Blend.entry,Blend.den_mk _ (by decide : 0<1),
      at_pack _ (mask_lt G r i),mask_bit G r i hj,he]

include h

theorem Scene.works {f : ℕ → Bool} (hc : testOn s f=true) (i : V) :
    f (mask G r i)=true := by
  have hh := each_iff.mp hc _ (mask_lt G r i)
  simpa only [valid_mask h.sc.tf h.root i,Bool.not_true,Bool.false_or] using hh

theorem Scene.order (hc : below s x y=true) (i : V) :
    load G w r x i ≤ load G w r y i := by
  apply mul_le_mul_of_nonneg_left _ (h.sc.hw.1 _)
  rw [Blend.entry,Blend.entry,div_le_div_iff₀ x.pos' y.pos']
  exact_mod_cast of_decide_eq_true (h.works hc i)

theorem Scene.sub (hc : bounded s x=true) : Subweight w (load G w r x) := by
  rw [bounded,Bool.and_eq_true] at hc
  intro i
  have a := h.order hc.1 i
  have b := h.order hc.2 i
  rw [load_zero] at a
  rw [load_one] at b
  exact ⟨a,b⟩

theorem Scene.empty (hc : independent s x=true) :
    density G (load G w r x)=0 := by
  have hz (i j : V) (he : G.Adj i j) :
      load G w r x i=0 ∨ load G w r x j=0 := by
    have hh := h.works (h.works hc i) j
    simp only [separation h.sc.tf r he,Bool.not_true,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at hh
    rcases hh with ha|ha
    · left; simp [load,Blend.entry,ha]
    · right; simp [load,Blend.entry,ha]
  simp only [density,energy]
  have hs : ∀ i j : V, (if G.Adj i j then load G w r x i*load G w r x j else 0)=0 := by
    intro i j
    split_ifs with he
    · exact mul_eq_zero.mpr (hz i j he)
    · rfl
  simp [hs]

theorem Scene.cap (hc : bounded s x=true) (hi : independent s x=true) :
    tot G w r x ≤ α := by
  have he := h.empty hi
  unfold density at he
  exact (h.sc.cap _ (h.sub hc) (by linarith only [he])).le

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Scene.empty
#print axioms L128.Bound23.Price.Fork.Scene.cap
