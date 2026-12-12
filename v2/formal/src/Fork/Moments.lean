import Fork.Tensor

/- Two independent positions in one label. We store twice the symmetric
product. For adjacent positions the expectation is twice the full cross
interaction, and for a square twice the ordered edge density. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host Flags Universal Universal.Fill
open scoped Classical
set_option maxHeartbeats 1500000

def polar (u v : Row) (t : Bool) (x : Label) :=
  if !t || x.e then atI u x.a*atI v x.b+atI v x.a*atI u x.b else 0
def pair (s : Stamp) (u v : Row) (t := false) : Row :=
  pack s.n fun i => polar u v t (s.label i)

def unite (m : ℕ) (u v : Row) := pack m (fun i => atI u i+atI v i)
def scale (m : ℕ) (d : ℤ) (u : Row) := pack m (fun i => d*atI u i)
def diff (m : ℕ) (u v : Row) := pack m (fun i => atI u i-atI v i)

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {r : ℕ → V} {s : Stamp}

def visible (G : SimpleGraph V) (r : ℕ → V) (u : Row) : V → ℝ :=
  fun i => (atI u (mask G r i):ℝ)
def localWeight (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u : Row) :=
  purchased w (visible G r u)
def moment (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u : Row) :=
  lawMean w (visible G r u)

theorem eval_unite (n : ℕ) (f : Vec) (u v : Row) :
    eval n f (unite n u v)=eval n f u+eval n f v := by
  rw [unite,eval_pack]
  simp only [Int.cast_add,mul_add,Finset.sum_add_distrib,eval]

theorem eval_diff (n : ℕ) (f : Vec) (u v : Row) :
    eval n f (diff n u v)=eval n f u-eval n f v := by
  rw [diff,eval_pack]
  simp only [Int.cast_sub,mul_sub,Finset.sum_sub_distrib,eval]

theorem eval_scale (n : ℕ) (f : Vec) (d : ℤ) (u : Row) :
    eval n f (scale n d u)=(d:ℝ)*eval n f u := by
  rw [scale,eval_pack,eval,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Int.cast_mul];ring

theorem single_edge (G : SimpleGraph V) (w a b : V → ℝ) :
    lawMean (Flags.productLaw w w) (fun z => if G.Adj z.1 z.2 then a z.1*b z.2 else 0) =
      interaction G (purchased w a) (purchased w b) := by
  rw [interaction_symm,interaction_eq_degree_sum]
  simp only [lawMean,Fintype.sum_prod_type,Flags.productLaw,purchased,weightedDegree,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

theorem eval_pair (hs : s.test=true) (tf : TriangleFree G) (hr : s.field.matches G r)
    (w : V → ℝ) (u v : Row) (t : Bool) :
    eval s.n (s.law G w r) (pair s u v t) =
      2*(if t then interaction G (localWeight G w r u) (localWeight G w r v)
        else moment G w r u*moment G w r v) := by
  rw [pair,eval_pack,Stamp.mean hs tf hr w (fun i => (polar u v t (s.label i):ℝ))]
  let f := visible G r u
  let g := visible G r v
  let A (p q : V → ℝ) (z : V × V) :=
    if ¬ t=true ∨ G.Adj z.1 z.2 then p z.1*q z.2 else 0
  have he (z : V × V) :
      (polar u v t (s.label (s.face G r z)):ℝ) = A f g z + A g f z := by
    rcases (Stamp.faces hs tf hr z).2 with h|h <;> rw [h] <;>
      by_cases h' : G.Adj z.1 z.2 <;> cases t <;>
      simp [polar,A,f,g,visible,h'] <;> ring
  simp only [he,lawMean_add]
  cases t
  · simp only [A,Bool.false_eq_true,not_false_eq_true,true_or,if_true,Flags.independent,
      if_false,moment,f,g]
    ring
  · simp only [A,not_true_eq_false,false_or,single_edge,if_true,localWeight,f,g]
    rw [interaction_symm G (purchased w (visible G r v))]
    ring

theorem eval_mass (hs : s.test=true) (tf : TriangleFree G) (hr : s.field.matches G r)
    (w : V → ℝ) (u v : Row) :
    eval s.n (s.law G w r) (pair s u v) =
      2*(moment G w r u*moment G w r v) := by
  simpa only [Bool.false_eq_true,if_false] using eval_pair hs tf hr w u v false

theorem eval_cross (hs : s.test=true) (tf : TriangleFree G) (hr : s.field.matches G r)
    (w : V → ℝ) (u v : Row) :
    eval s.n (s.law G w r) (pair s u v true) =
      2*interaction G (localWeight G w r u) (localWeight G w r v) := by
  simpa only [if_true] using eval_pair hs tf hr w u v true

theorem eval_cost (hs : s.test=true) (tf : TriangleFree G) (hr : s.field.matches G r)
    (w : V → ℝ) (u : Row) :
    eval s.n (s.law G w r) (pair s u u true) = 2*density G (localWeight G w r u) := by
  rw [eval_cross hs tf hr,interaction_self,density]

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.eval_pair
