import Bound23.TwoSlots
import Bound23.Data

/- The two positions paying for a square are disjoint from the energy
   pair. This is independence of positions, allowing repeated vertices. -/
namespace L128.Bound23
open Erdos128 Host Universal Universal.Price Flags PSD Bank
noncomputable section
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] {w : V → ℝ} {G : SimpleGraph V}
variable {n : ℕ} {idx : V → ℕ} {f : Field} {u : Point}

theorem pushed_pair (w : V → ℝ) (hi : ∀ i, idx i < n) (B : ℕ → ℕ → ℝ) :
    lawMean (Flags.productLaw w w) (fun z => B (idx z.1) (idx z.2)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, push w idx i * push w idx j * B i j := by
  rw [Flags.fubini w w (fun x y => B (idx x) (idx y))]
  rw [← push_sum hi w (fun i => lawMean w (fun y => B i (idx y)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← push_sum hi w (B i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem pushed_form {a : Form} (w : V → ℝ) (hi : ∀ i, idx i < a.dim) (X : Packed) :
    lawMean (Flags.productLaw w w) (fun z => (a.get X (idx z.1) (idx z.2):ℝ)) =
      quad (a.mat X) (fun i => push w idx i) := by
  rw [pushed_pair w hi (fun i j => (a.get X i j:ℝ))]
  unfold quad Form.mat
  simp only [← Fin.sum_univ_eq_sum_range]

def Weighting.mkQ (u : Weighting) : ℕ → ℝ :=
  match u with
  | .one => fun _ => 1
  | .square q => fun i => (q.signed i:ℝ)
  | .matrix a => fun i => (a.q.signed i:ℝ)

def Weighting.firstM (u : Weighting) (i j : ℕ) : ℝ :=
  match u with
  | .matrix a => a.get a.X i j
  | _ => 0
def Weighting.lastM (u : Weighting) (i j : ℕ) : ℝ :=
  match u with
  | .matrix a => a.get a.V i j
  | _ => 0

theorem dim_agrees (h : f.test = true) {a : Form} (hu : f.weighting = .matrix a) :
    a.dim = f.dim := by
  simp only [Field.test,hu,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.2.2

theorem q_mean (h : f.test = true) (hw : Normalized w) (hi : ∀ i, idx i < f.dim) :
    lawMean (Flags.productLaw w w) (fun z => f.weighting.mkQ (idx z.1) * f.weighting.mkQ (idx z.2)) =
      f.weighting.fee f.dim (push w idx) := by
  rw [independent w w (fun i => f.weighting.mkQ (idx i)) (fun i => f.weighting.mkQ (idx i)),← sq]
  cases hx : f.weighting with
  | one => simp only [Weighting.mkQ,Weighting.fee,lawMean_const hw,one_pow]
  | square q =>
    rw [← push_sum hi w (Weighting.mkQ (.square q))]
    simp only [Weighting.fee,Weighting.mkQ,mul_comm (push w idx _)]
  | matrix a =>
    have hh := dim_agrees h hx
    rw [← push_sum hi w (Weighting.mkQ (.matrix a)),← hh]
    simp only [Weighting.fee,Weighting.mkQ,mult,Form.vector]
    rw [Fin.sum_univ_eq_sum_range (fun j => (a.q.signed j:ℝ)*push w idx j)]
    simp only [mul_comm (push w idx _)]

def Point.tax (u : Point) : ℝ := if u.root = 0 then u.p.k/u.den else 0

theorem tax_mean (h : f.test = true) (hc : Bank.compatible u f = true)
    (w : V → ℝ) (hi : ∀ i, idx i < f.dim) (d : ℝ) :
    u.tax * ((lawMean (Flags.productLaw w w) (fun z =>
        f.weighting.firstM (idx z.1) (idx z.2)) +
      d^2 * lawMean (Flags.productLaw w w) (fun z =>
        f.weighting.lastM (idx z.1) (idx z.2)))/2) =
      u.tax * f.weighting.buffer f.dim (push w idx) d := by
  unfold Bank.compatible at hc
  cases hx : f.weighting with
  | one =>
    simp only [hx,decide_eq_true_eq] at hc
    simp [Point.tax,hc]
  | square q =>
    simp only [hx,decide_eq_true_eq] at hc
    simp [Point.tax,hc.1]
  | matrix a =>
    have hi' : ∀ i, idx i < a.dim := by rw [dim_agrees h hx]; exact hi
    simp only [Weighting.firstM,Weighting.lastM,Weighting.buffer]
    rw [pushed_form w hi' a.X,pushed_form w hi' a.V]

def extendBits (u : Point) (G : SimpleGraph V) (p : V → ℝ) (r : ℕ → V)
    (idx : V → ℕ) (u0 : Weighting) (e m : V × V) : ℝ :=
  (u0.mkQ (idx m.1)*u0.mkQ (idx m.2))*u.observation G p r e +
  u.tax*((u0.firstM (idx m.1) (idx m.2) +
    (excess p e.1*excess p e.2)*u0.lastM (idx m.1) (idx m.2))/2)

theorem Point.multiply (u : Point) (G : SimpleGraph V) (P : V → ℝ)
    (r : ℕ → V) (d W Y : ℝ) :
    W*quote G P r d 1 0 u+u.tax*Y = quote G P r d W Y u := by
  by_cases h : u.root = 0 <;> simp [quote,cost,tax,h]

theorem extended_average (h : f.test = true) (hc : Bank.compatible u f = true)
    (G : SimpleGraph V) (hw : Normalized w) (p : V → ℝ) (r : ℕ → V)
    (hi : ∀ i, idx i < f.dim) :
    lawMean (Flags.productLaw w w) (fun e => lawMean (Flags.productLaw w w)
      (extendBits u G p r idx f.weighting e)) =
      let d := imbalance (purchased w p)
      let m := push w idx
      quote G (purchased w p) r d (f.weighting.fee f.dim m)
        (f.weighting.buffer f.dim m d) u := by
  let W := Flags.productLaw w w
  let X := fun m : V × V => f.weighting.firstM (idx m.1) (idx m.2)
  let Y := fun m : V × V => f.weighting.lastM (idx m.1) (idx m.2)
  have he (e : V × V) : lawMean W (extendBits u G p r idx f.weighting e) =
      f.weighting.fee f.dim (push w idx)*u.observation G p r e +
      u.tax*((lawMean W X+(excess p e.1*excess p e.2)*lawMean W Y)/2) := by
    unfold extendBits W X Y
    rw [lawMean_add, mean_right, q_mean h hw hi, lawMean_smul, mean_div,lawMean_add,lawMean_smul]
  have hd : lawMean W (fun e => excess p e.1 * excess p e.2) =
      imbalance (purchased w p)^2 := by
    rw [show W = Flags.productLaw w w from rfl,independent,excess_average hw,sq]
  change lawMean W (fun e => lawMean W (extendBits u G p r idx f.weighting e)) = _
  simp only [he]
  rw [lawMean_add, lawMean_smul, lawMean_smul, mean_div, lawMean_add,
    lawMean_const (product_normalized hw hw), mean_right, hd]
  unfold W X Y
  rw [tax_mean h hc w hi,Point.expectation u G hw,Point.multiply]

end
end L128.Bound23
#print axioms L128.Bound23.pushed_pair
#print axioms L128.Bound23.extended_average
