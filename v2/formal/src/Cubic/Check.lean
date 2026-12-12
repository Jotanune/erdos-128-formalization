import Cubic.Law
import Cubic.Reader
import Operator.Apply

namespace L128.Bound23.Cubic
open Erdos128 Host Host.Plain Flags Universal Price Operator
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u

noncomputable section
def Usable (q : Quote) : Prop :=
  Quote.Valid.{u} q ∧
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ},
    ∀ tf : TriangleFree G, Normalized w → NoCheapHalf G w (23/1000) →
    59/200 ≤ density G w → density G w ≤ (q.lo:ℝ)/10000 →
    0 ≤ ∑ j ∈ Finset.range book8.size, (Terminal.plain tf).P w j * q.lower.signed j

def Granted (xs : List Quote) : Prop := ∀ q ∈ xs, Usable.{u} q
theorem Granted.regular {xs : List Quote} (h : Granted.{u} xs) : Approved.{u} xs :=
  fun q hq => (h q hq).1

variable {sheet : Sheet} {a : Rule} {q : Quote}

theorem invoice (ha : Sound a) (z : Panel) (hs : Proof 0 410 sheet)
    (i : ℕ) (hi : i < 410) :
    (lines (a.grid z) ((sheet i)[a.f.address]?.getD []) : ℝ) =
      ((contents a.f.field i).map (fun v => 4*a.den^5*a.paint z v)).sum := by
  have hf := ha.shape
  simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq] at hf
  have H := hs i (Nat.zero_le _) hi a.f.address hf.1.1.1
  have eq : pattern a.f.field = key a.f.address := hf.1.1.2.2.2.symm
  have hh : contents a.f.field i = select (arity a.f.address) (book8.get i)
      (key a.f.address) Even.perms := by
    rw [contents,eq];rfl
  rw [lines_real,← H (fun x => ((a.grid z).fetch x:ℝ)),← hh]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sampled hv
  rw [fetch_ok ha z h₁ h₂ h₃ h₄]
  exact value_real ha.pos ha.threshold _ _ _ _ _ _

theorem node {i : ℕ} {z : Panel} (ha : Sound a)
    (h : 10000*z.s=i*a.H) : (a.side z).s = i/10000 := by
  dsimp only [Rule.side]
  rw [div_eq_div_iff ha.pos.ne' (by norm_num),mul_comm]
  unfold Rule.den
  exact_mod_cast h

theorem cash (bcl : Selection.Partitions.{u}) (hs : Proof 0 410 sheet) (ha : a.test = true)
    (hf : fits sheet a q = true) : Usable.{u} q := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,each_iff,beq_iff_eq] at hf
  have hv := verified ha
  have hh : (0:ℝ) ≤ 4*a.den^5 := by have := hv.pos; positivity
  constructor
  · intro V _ G w t tf hw ce ht hu he
    have hr : density G w = linear t (a.side a.lo).s (a.side a.hi).s := by
      rw [node hv hf.1.1,node hv hf.1.2];exact he
    refine (mul_nonneg hh (success bcl ha tf hw ce ht hu hr)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi : j < 410 := Finset.mem_range.mp hj
    obtain ⟨hl,hu'⟩ := hf.2 j hi
    rw [mul_left_comm,Quote.evaluate,hl,hu',invoice hv a.lo hs j hi,invoice hv a.hi hs j hi]
    exact congrArg (fun x : ℝ => (Terminal.plain tf).P w j*x)
      (scale_sum (a.paint a.lo) (a.paint a.hi) t (4*a.den^5) (contents a.f.field j)).symm
  · intro V _ G w tf hw ce hl hu
    have hr : density G w ≤ (a.side a.lo).s := by rw [node hv hf.1.1];exact hu
    refine (mul_nonneg hh (previous bcl ha tf hw ce hl hr)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi : j < 410 := Finset.mem_range.mp hj
    rw [mul_left_comm,(hf.2 j hi).1,invoice hv a.lo hs j hi]
    congr 1
    generalize contents a.f.field j = xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem obtain_all (bcl : Selection.Partitions.{u}) (hs : Proof 0 410 sheet)
    {ds : List Rule} {xs : List Quote}
    (ha : ds.all Rule.test = true) (hc : confirms sheet ds xs = true) :
    Granted.{u} xs := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [Granted]
    | cons => contradiction
  | cons a ds ih =>
    cases xs with
    | nil => contradiction
    | cons q qs =>
      rw [confirms,Bool.and_eq_true] at hc
      rw [List.all_cons,Bool.and_eq_true] at ha
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hm
      · exact cash bcl hs ha.1 hc.1
      · exact ih ha.2 hc.2 v hm
end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.cash
#print axioms L128.Bound23.Cubic.obtain_all
