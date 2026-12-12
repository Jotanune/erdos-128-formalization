import Ramp.Analytic
import Operator.Projection

namespace L128.Bound23.Ramp
open Universal Erdos128 Host Host.Plain Flags PSD Price Operator
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u

def rates (t : Layer) (f : Base) (c : Part) (s h : ℚ) (k : ℕ) : Bool :=
  let v : ℚ := k
  decide ((t.fee:ℚ) = v^2*(2*target) ∧ (t.zero:ℚ) = v^2*h*(0-s) ∧ (t.edge:ℚ) = v^2*h*(1-s)) &&
  each (2^f.n) fun i =>
   decide ((t.amount.signed i:ℚ) = v*f.amount i ∧ (t.dev.signed i:ℚ) = v*f.dev i ∧
     (t.plus.signed i:ℚ) = v*(s-4*target+tariff f c i + light*f.dev i) ∧
     (t.minus.signed i:ℚ) = v*(s-4*target-tariff f c i + light*f.dev i))

def test (t : Stencil) : Bool :=
  let p := t.pair
  decide (0 < t.scale ∧ (59:ℚ)/200 ≤ p.lo) && rates t.left p.base p.lower p.lo (p.correction p.lo) t.scale &&
    rates t.right p.base p.upper p.hi (p.correction p.hi) t.scale

variable {f : Base} {p : Pair} {c : Part} {t : Layer} {k i : ℕ} {s h : ℚ}

theorem point (ht : rates t f c s h k = true) (hi : i < 2^f.n) :
    (t.amount.signed i:ℝ) = k*(f.amount i:ℝ) ∧ (t.dev.signed i:ℝ) = k*(f.dev i:ℝ) ∧
    (t.plus.signed i:ℝ) = k*fee s light (f.dev i) (tariff f c i) ∧
    (t.minus.signed i:ℝ) = k*saving s light (f.dev i) (tariff f c i) := by
  simp only [rates,Bool.and_eq_true,decide_eq_true_eq,each_iff] at ht
  obtain ⟨ha,hb,hc,hd⟩ := ht.2 i hi
  have transport {x : ℤ} {y : ℚ} (e : (x:ℚ) = y) : (x:ℝ) = y := by exact_mod_cast e
  rw [transport ha,transport hb,transport hc,transport hd]
  simp only [fee,saving,target,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_ofNat,and_self]

theorem constants (ht : rates t f c s h k = true) (e : Bool) :
    (t.fee:ℝ) = (k:ℝ)^2*(2*(23/1000)) ∧
    ((if e then t.edge else t.zero : ℤ):ℝ) = (k:ℝ)^2*(h:ℝ)*((if e then 1 else 0)-s) := by
  simp only [rates,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨ha,hb,hc⟩ := ht.1
  have transport {x : ℤ} {y : ℚ} (e : (x:ℚ) = y) : (x:ℝ) = y := by exact_mod_cast e
  cases e <;> simp only [Bool.false_eq_true,if_false,if_true,transport ha,transport hb,transport hc,
    target,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_div,Rat.cast_sub,
    Rat.cast_one,Rat.cast_zero,and_self]

theorem identity (ht : rates t f c s h k = true) {a : Tile}
    (hi : a.x < 2^f.n) (hj : a.y < 2^f.n) :
    (price t f c a:ℝ) = 4*(k:ℝ)^2 * literal' f c s h a := by
  obtain ⟨hp,hd,hu,hv⟩ := point ht hi
  obtain ⟨hp',hd',hu',hv'⟩ := point ht hj
  obtain ⟨hb,he⟩ := constants ht a.xy
  have hh : ((if a.xy then t.amount.signed a.x*t.amount.signed a.y else 0 : ℤ):ℝ) =
      (k:ℝ)^2 * (if a.xy then (f.amount a.x:ℝ)*(f.amount a.y:ℝ) else 0) := by
    split_ifs <;> simp only [Int.cast_mul,hp,hp',Int.cast_zero] <;> ring
  simp only [Operator.price,product3,left3,right3,literal',core,Base.form,Int.cast_add,Int.cast_sub,
    Int.cast_mul,Int.cast_ofNat,hh,hd,hu,hv,hd',hu',hv',hb,he]
  ring

theorem invoice {f : Base} (hf : f.test = true) {c : Part} {t : Layer} {k : ℕ} {s h : ℚ}
    (ht : rates t f c s h k = true) {sheet : Sheet} (hs : Proof 0 410 sheet)
    (i : ℕ) (hi : i < 410) :
    (lines (remember f c t) ((sheet i)[f.address]?.getD []) : ℝ) =
      ((contents f.field i).map (fun a => 4*(k:ℝ)^2*literal' f c s h a)).sum := by
  simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq] at hf
  have H := hs i (Nat.zero_le _) hi f.address hf.1.1.1
  have eq : pattern f.field = key f.address := hf.1.1.2.2.2.symm
  have hh : contents f.field i = select (arity f.address) (book8.get i) (key f.address) Even.perms := by
    rw [contents,eq];rfl
  rw [lines_real,← H (fun a => ((remember f c t).value a:ℝ)),← hh]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sampled ha
  rw [remember_ok _ _ _ h₁ h₂ h₃ h₄]
  exact identity ht h₁ h₂

variable {sheet : Sheet} {q : Quote}
theorem cash (bcl : Selection.Partitions.{u}) {z : Stencil}
    (hs : Proof 0 410 sheet) (hp : z.pair.Valid) (hc : test z = true)
    (hf : fits sheet z q = true) : Quote.Valid.{u} q := by
  intro V _ G w t tf hw ce ht hu he
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,each_iff,beq_iff_eq] at hf
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd := hp.1
  simp only [Pair.test,Bool.and_eq_true] at hd
  have hh : density G w = linear t z.pair.lo z.pair.hi := by
    rw [hf.1.1,hf.1.2]
    push_cast
    exact he
  have hl : 59/200 ≤ (z.pair.lo:ℝ) := by
    have e : (((59:ℚ)/200:ℚ):ℝ) ≤ z.pair.lo := Rat.cast_le.mpr hc.1.1.2
    push_cast at e;exact e
  have hd' : (z.pair.lo:ℝ) < z.pair.hi := Rat.cast_lt.mpr (of_decide_eq_true hd.2)
  have hr : 59/200 ≤ density G w := by
    rw [hh];unfold linear
    linarith only [hl,mul_nonneg ht (sub_nonneg.mpr hd'.le)]
  have h := physical' bcl hp tf hw ce hr ht hu hh
  refine (mul_nonneg (show (0:ℝ) ≤ 4*z.scale^2 by positivity) h).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi : j < 410 := Finset.mem_range.mp hj
  obtain ⟨hl,hr⟩ := hf.2 j hi
  rw [mul_left_comm,Quote.evaluate,hl,hr,invoice hd.1.1.1 hc.1.2 hs j hi,invoice hd.1.1.1 hc.2 hs j hi]
  exact congrArg (fun x : ℝ => (Terminal.plain tf).P w j * x)
    (scale_sum (lower z.pair) (upper z.pair) t (4*(z.scale:ℝ)^2) (contents z.pair.base.field j)).symm

theorem obtain_all (bcl : Selection.Partitions.{u}) (hs : Proof 0 410 sheet) {ds : List Decomp} {xs : List Quote}
    (ha : ds.all Decomp.test = true) (hb : ds.all (fun d => test d.stencil) = true)
    (hc : confirms sheet ds xs = true) : Approved.{u} xs := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [Approved]
    | cons => contradiction
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons q qs =>
      simp only [List.all_cons,Bool.and_eq_true,confirms] at ha hb hc
      intro c h
      rcases List.mem_cons.mp h with rfl|h'
      · exact cash bcl hs (decompose ha.1) hb.1 hc.1
      · exact ih ha.2 hb.2 hc.2 c h'

end L128.Bound23.Ramp
#print axioms L128.Bound23.Ramp.identity
#print axioms L128.Bound23.Ramp.invoice
#print axioms L128.Bound23.Ramp.cash
#print axioms L128.Bound23.Ramp.obtain_all
