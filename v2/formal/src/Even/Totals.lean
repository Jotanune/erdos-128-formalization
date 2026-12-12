import Even.Assemble
import Bound23.CheckPanel

/-! Scale by the positive common denominator, sum exactly by node,
then use the physical nonnegative Bernstein weights on the active band. -/
namespace L128.Bound23.Even
open Erdos128 Host Host.Plain Universal Universal.Terminal Cover Ceiling Lanes

def divisor : Nat := 40320*10^20
def unitCost (a : Term) : Nat := (a.num*divisor)/a.den
def scaleTest (a : Term) : Bool := decide (0 < a.den ∧ unitCost a*a.den = a.num*divisor)
def prepare (n : Nat) (a : Term) := (a.inputs n,unitCost a)
def priced (j : Nat) (x : Nat × Nat) : Int :=
  ((Lanes.offset:Int) - ((x.1 >>> (416*j)) % Lanes.base:Nat)) * x.2
def chargeAt (s : Slab) (xs : List Term) (i j : Nat) : Int :=
  ((xs.map (prepare (cells s))).map (priced (coord s i j))).sum
def checkTerms (s : Slab) (z : Array Nat) (start : Nat) (xs : List Term) : Bool :=
  let v := xs.map (prepare (cells s))
  decide (start+s.panel.nodes ≤ 14) && xs.all scaleTest &&
    each s.panel.nodes (fun i => each s.panel.hosts fun j =>
      (v.map (priced (coord s i j))).sum == decoded (atHost z j) (start+i) 161280)

variable {s : Slab} {a : Term} {xs : List Term} {z : Array Nat} {start : Nat}

theorem scaled (ha : scaleTest a = true) (s : Slab) (i j : Nat) :
    (priced (coord s i j) (prepare (cells s) a):ℝ) =
      (divisor:ℝ) * contribution s a i j := by
  rw [scaleTest,decide_eq_true_eq] at ha
  have hn : (0:ℝ) < a.den := by exact_mod_cast ha.1
  have E : (unitCost a:ℝ) * a.den = a.num * (divisor:ℝ) := by exact_mod_cast ha.2
  have e : priced (coord s i j) (prepare (cells s) a) =
      a.value (cells s) (coord s i j) * ↑(unitCost a) := by
    simp only [priced,prepare,Term.value,Lanes.digit,Lanes.base,Lanes.bits,
      Nat.shiftRight_eq_div_pow,pow_mul]
  rw [e,contribution,Term.charge]
  push_cast
  rw [← mul_div_assoc,eq_div_iff hn.ne',mul_assoc, E]
  ring

theorem charged_node (h : xs.all scaleTest = true) (s : Slab) (i j : Nat) :
    (chargeAt s xs i j:ℝ) =
      (divisor:ℝ) * (xs.map (fun x => contribution s x i j)).sum := by
  induction xs with
  | nil => simp [chargeAt]
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    change (↑(priced (coord s i j) (prepare (cells s) a) + chargeAt s xs i j):ℝ) = _
    rw [Int.cast_add,scaled h.1,ih h.2,List.map_cons,List.sum_cons,mul_add]

theorem checkTerms_sound (h : checkTerms s z start xs = true) : start+s.panel.nodes ≤ 14 ∧
    ∀ i < s.panel.nodes, ∀ j < s.panel.hosts,
      (divisor:ℝ) * (xs.map (fun x => contribution s x i j)).sum =
        decoded (atHost z j) (start+i) 161280 := by
  simp only [checkTerms,Bool.and_eq_true,decide_eq_true_eq,each_iff,beq_iff_eq] at h
  refine ⟨h.1.1,?_⟩
  intro i hi j hj
  rw [← charged_node h.1.2]
  exact congrArg Int.cast (h.2 i hi j hj)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
  {ds : List Nat} {d0 d2 d4 d6 : Deck}

theorem component_positive (tf : TriangleFree G) (hw : Normalized w)
    (hs : s.test = true) (hr : Holds s.active (density G w))
    (h0 : d0.Valid) (h2 : d2.Valid) (h4 : d4.Valid) (h6 : d6.Valid)
    (hc : complete 8 ds = true)
    (hz : checkHosts book8 ds d0 d2 d4 d6 z 0 book8.size = true)
    (h : checkTerms s z start xs = true) :
    0 ≤ (xs.map (valueAt s tf w)).sum := by
  obtain ⟨_,he,hp,hsupp,_⟩ := Slab.geometry hs hr
  let t := (density G w-s.support.lo)/(s.support.hi-s.support.lo)
  have ht : 0 < (s.support.hi:ℝ)-s.support.lo := sub_pos.mpr (by exact_mod_cast hp)
  have hl : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsupp.1) ht.le
  have hu : t ≤ 1 := (div_le_one ht).mpr (sub_le_sub_right hsupp.2 _)
  have hd : (0:ℝ) < divisor := by norm_num [divisor]
  obtain ⟨hcells,heq⟩ := checkTerms_sound h
  rw [true_sum,Ceiling.total]
  apply Finset.sum_nonneg
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : start+i < 14 := by omega
  have H := paid_positive h0 h2 h4 h6 hc hz (plain tf) hw hidx
  rw [← he] at H
  refine le_of_mul_le_mul_left ?_ hd
  rw [mul_zero,Finset.mul_sum]
  apply le_of_le_of_eq (mul_nonneg (Nodes.nonneg hl hu (s.panel.nodes-1) i) H)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [← heq i hi' j (Finset.mem_range.mp hj)]
  unfold weights mix
  dsimp only [t]
  ring

end L128.Bound23.Even
#print axioms L128.Bound23.Even.component_positive
