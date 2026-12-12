import Universal.Bound
import Verify.GramTransfer
import Mathlib.Data.Nat.Choose.Sum

/-! Exact binomial mixture of the density nodes. These identities use
the true density of the same graph in every node. -/
namespace L128.Universal.Nodes
open Erdos128 Flags Host
noncomputable section
set_option maxHeartbeats 600000

def prob (m : Nat) (t : ℝ) (i : Nat) : ℝ :=
  t^i*(1-t)^(m-i)*(m.choose i:ℝ)

def node (l h : ℝ) (m i : Nat) := l+(h-l)*i/m

theorem nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m i : Nat) : 0 ≤ prob m t i := by
  have hn := sub_nonneg.mpr hu
  unfold prob
  positivity

theorem mass (m : Nat) (t : ℝ) : ∑ i ∈ Finset.range (m+1), prob m t i = 1 := by
  unfold prob
  rw [← add_pow,show t+(1-t)=1 by ring,one_pow]

theorem next_index (m i : Nat) (t : ℝ) :
    prob (m+1) t (i+1) * ((i+1:Nat):ℝ) = ((m+1:Nat):ℝ)*t * prob m t i := by
  have h := congrArg (fun z : Nat => (z:ℝ)) (Nat.succ_mul_choose_eq m i)
  dsimp only at h
  simp only [Nat.succ_eq_add_one,Nat.cast_mul] at h
  unfold prob
  rw [mul_assoc _ (((m+1).choose (i+1)):ℝ),← h,pow_succ,Nat.add_sub_add_right]
  ring

theorem expectation (m : Nat) (t : ℝ) :
    ∑ i ∈ Finset.range (m+1), prob m t i * i = (m:ℝ)*t := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [next_index,← Finset.mul_sum,mass,Nat.cast_zero,mul_zero,add_zero,mul_one]

theorem barycenter {m : Nat} (hm : 0 < m) (l h t : ℝ) :
    ∑ i ∈ Finset.range (m+1), prob m t i * node l h m i = l+(h-l)*t := by
  have he (i : Nat) : prob m t i * node l h m i =
      l * prob m t i + ((h-l)/m) * (prob m t i * i) := by unfold node; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,mass,expectation,mul_one]
  have hp : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem adjacent {m j : Nat} (hj : j < m) (t : ℝ) :
    ((m-j:Nat):ℝ)*prob m t j*t =
      ((j+1:Nat):ℝ)*prob m t (j+1)*(1-t) := by
  have hc := congrArg (fun z : Nat => (z:ℝ)) (Nat.choose_succ_right_eq m j)
  dsimp only at hc
  simp only [Nat.cast_mul] at hc
  unfold prob
  have hp : (1-t)^(m-j) = (1-t)^(m-(j+1))*(1-t) := by
    conv_lhs => rw [show m-j=m-(j+1)+1 by omega,pow_succ]
  rw [hp,pow_succ]
  linarith only [congrArg (fun z : ℝ => z*(t^j*t)*(1-t)^(m-(j+1))*(1-t)) hc]

/-- Neighboring measures are linked, even at the endpoints. J is the
joint event of a six-slot root indicator and the edge in two free slots. -/
theorem link {m j : Nat} (hj : j < m) {l h r J R : ℝ}
    (hne : l < h) (he : J = r*R) :
    let t := (r-l)/(h-l)
    ((m-j:Nat):ℝ)*prob m t j*((J-l*R)/(h-l)) +
      ((j+1:Nat):ℝ)*prob m t (j+1)*((J-h*R)/(h-l)) = 0 := by
  let t := (r-l)/(h-l)
  have ha : (J-l*R)/(h-l) = t*R := by unfold t; rw [he]; ring
  have hb : (J-h*R)/(h-l) = -(1-t)*R := by
    have hu := sub_pos.mpr hne
    unfold t
    rw [he]
    field_simp
    ring
  dsimp only
  rw [ha,hb]
  linarith only [congrArg (fun z : ℝ => z*R) (adjacent hj t)]

variable {V : Type*} [Fintype V] {w : V → ℝ} {a b : Nat}

theorem graph_link {m j : Nat} (hj : j < m) {l h : ℝ} (hne : l < h)
    (R : (Fin a → V) → ℝ) (edge : (Fin b → V) → ℝ) (w : V → ℝ) :
    let r := lawMean (iid w b) edge
    let t := (r-l)/(h-l)
    let e := lawMean (iid w a) R
    let J := lawMean (iid w (a+b)) (fun x => R (first b x) * edge (last a x))
    ((m-j:Nat):ℝ)*prob m t j*((J-l*e)/(h-l)) +
      ((j+1:Nat):ℝ)*prob m t (j+1)*((J-h*e)/(h-l)) = 0 :=
  link hj hne ((disjoint w R edge).trans (mul_comm _ _))

end
end L128.Universal.Nodes
#print axioms L128.Universal.Nodes.mass
#print axioms L128.Universal.Nodes.graph_link
