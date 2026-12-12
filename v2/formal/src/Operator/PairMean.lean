import Operator.Base

namespace L128.Bound23.Operator
open Universal Erdos128 Host Flags PSD Price
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {w : V → ℝ} {G : SimpleGraph V}

def fee (s C D L : ℝ) := s - 4*(23/1000) + L + C*D
def saving (s C D L : ℝ) := s - 4*(23/1000) - L + C*D

def core (s C h p j x y m n W X Y : ℝ) :=
  W * (p - 2*(23/1000) - (fee s C x m * y + x * fee s C y n)/4) +
  ((saving s C x m * saving s C y n + h*(j-s))*X + x*y*Y)/4

def evaluation (s C h p j x m W X Y : ℝ) :=
  Universal.Price.price (23/1000) s m C x p W X Y + h*(j-s)*X/4

def edgeBit (G : SimpleGraph V) (x : V × V) : ℝ :=
  if G.Adj x.1 x.2 then 1 else 0

theorem bit_mean (G : SimpleGraph V) (w : V → ℝ) :
    lawMean (Flags.productLaw w w) (edgeBit G) = density G w := by
  have hp : purchased w (fun _ => 1) = w := by ext; simp [purchased]
  have he : edgeMoment G (fun _ => 1) = edgeBit G := by ext; simp [edgeMoment,edgeBit]
  rw [← he,edge_average,hp];rfl

theorem fee_mean (hw : Normalized w) (s C : ℝ) (d m : V → ℝ) :
    lawMean w (fun i => fee s C (d i) (m i)) = fee s C (lawMean w d) (lawMean w m) := by
  unfold fee
  rw [lawMean_add,lawMean_add,lawMean_const hw,lawMean_smul]

theorem saving_mean (hw : Normalized w) (s C : ℝ) (d m : V → ℝ) :
    lawMean w (fun i => saving s C (d i) (m i)) = saving s C (lawMean w d) (lawMean w m) := by
  unfold saving
  rw [lawMean_add,lawMean_sub,lawMean_const hw,lawMean_smul]

def pairPrice (G : SimpleGraph V) (s C h : ℝ) (p d m : V → ℝ) (e : V × V) (W X Y : ℝ) :=
  core s C h (edgeMoment G p e) (edgeBit G e)
    (d e.1) (d e.2) (m e.1) (m e.2) W X Y

theorem pair_mean (G : SimpleGraph V) (hw : Normalized w) (s C h : ℝ) (p d m : V → ℝ) (W X Y : ℝ) :
    lawMean (Flags.productLaw w w) (fun e => pairPrice G s C h p d m e W X Y) =
      evaluation s C h (2*energy G (purchased w p)) (density G w) (lawMean w d) (lawMean w m) W X Y := by
  let f := fun i => fee s C (d i) (m i)
  let a := fun i => saving s C (d i) (m i)
  unfold pairPrice core
  rw [lawMean_add,lawMean_smul,lawMean_sub,lawMean_sub,edge_average,
    lawMean_const (product_normalized hw hw),mean_div,lawMean_add,independent w w f d,
    independent w w d f,mean_div,lawMean_add,mean_right,mean_right,
    lawMean_add,lawMean_smul,lawMean_sub,lawMean_const (product_normalized hw hw),bit_mean,
    independent w w a a,independent w w d d]
  unfold f a
  rw [fee_mean hw,saving_mean hw]
  unfold evaluation Universal.Price.price Universal.Price.R Universal.Price.U saving fee
  ring

theorem separate (p : V → ℝ) (s C h a j x y m n : ℝ) (W X Y : V → ℝ) :
    lawMean p (fun v => core s C h a j x y m n (W v) (X v) (Y v)) =
      core s C h a j x y m n (lawMean p W) (lawMean p X) (lawMean p Y) := by
  unfold core
  rw [lawMean_add,mean_right,mean_div,lawMean_add,lawMean_smul,lawMean_smul]

theorem multiplier {n : ℕ} (w : V → ℝ) (u : Packed)
    {i : V → ℕ} (hi : ∀ v, i v < n) :
    lawMean (Flags.productLaw w w) (fun p => (u.signed (i p.1):ℝ)*u.signed (i p.2)) =
      mult (fun k : Fin n => u.signed k) (fun k => push w i k) := by
  rw [independent w w (fun v => (u.signed (i v):ℝ)) (fun v => (u.signed (i v):ℝ)),← sq]
  rw [← push_sum hi w (fun j => (u.signed j:ℝ)),mult,
    Fin.sum_univ_eq_sum_range (fun j => (u.signed j:ℝ)*push w i j)]
  simp only [mul_comm (push w i _)]

theorem with_matrix (G : SimpleGraph V) (hw : Normalized w)
    (s C h : ℝ) (p d m : V → ℝ) (u : Form) (i : V → ℕ) (hi : ∀ v, i v < u.dim) :
    let a : Fin u.dim → ℝ := fun k => push w i k
    lawMean (Flags.productLaw w w) (fun e =>
      lawMean (Flags.productLaw w w) (fun z =>
        pairPrice G s C h p d m e
          ((u.q.signed (i z.1):ℝ)*u.q.signed (i z.2))
          (u.get u.X (i z.1) (i z.2)) (u.get u.V (i z.1) (i z.2)))) =
      evaluation s C h (2*energy G (purchased w p)) (density G w) (lawMean w d) (lawMean w m)
        (mult u.vector a) (quad (u.mat u.X) a) (quad (u.mat u.V) a) := by
  have H (e : V × V) := separate (Flags.productLaw w w) s C h (edgeMoment G p e) (edgeBit G e)
    (d e.1) (d e.2) (m e.1) (m e.2)
    (fun z => (u.q.signed (i z.1):ℝ)*u.q.signed (i z.2))
    (fun z => (u.get u.X (i z.1) (i z.2):ℝ)) (fun z => (u.get u.V (i z.1) (i z.2):ℝ))
  simp only [pairPrice,H,multiplier w u.q hi,pushed_form w hi u.X,pushed_form w hi u.V]
  exact pair_mean G hw s C h p d m _ _ _

end
end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.with_matrix
