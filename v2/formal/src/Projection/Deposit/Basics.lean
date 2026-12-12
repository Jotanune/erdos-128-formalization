import Projection.Deposit.Chart

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Curve.Reserve
namespace Rooted
variable {s : Chart} [Fintype V] {r : ℕ→V} (h : Rooted s G w r)
include h

theorem limits : s.n≤20 ∧ s.left<4 ∧ s.right<4 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.localTest).1).2
theorem code (v : V) :
    let y:=Fork.mask G r v
    s.rank y<s.n ∧ s.code (s.rank y)=y ∧
    s.x[s.rank y]?.getD 0≤s.den ∧ s.q[s.rank y]?.getD 0≤s.den := by
  have he:=each_iff.mp (Bool.and_eq_true_iff.mp h.localTest).2 _ (Fork.mask_lt G r v)
  rw [if_pos (Fork.valid_mask h.live.sc.tf h.live.root v)] at he
  exact of_decide_eq_true he

theorem clock_ok : 0≤clock s (density G w) ∧ clock s (density G w)≤1 := by
  have hp : (0:ℝ)<s.Δ:=by exact_mod_cast s.delta.1
  have he : (s.lo:ℝ)+s.Δ=s.hi:=by exact_mod_cast s.delta.2
  exact ⟨div_nonneg (sub_nonneg.mpr h.low) hp.le,
    (div_le_one hp).mpr (by linarith only [h.high,he])⟩

theorem column (k : ℕ) (v : V) : s.column k (Fork.mask G r v)≤s.den := by
  have hx:=(h.code v).2.2
  unfold Chart.column Chart.part
  dsimp only
  split_ifs <;> omega
theorem subset (k : ℕ) : Subweight w (load s G w r k) := by
  intro i
  have hn := h.live.sc.hw.1 i
  have hs : (0:ℝ)<s.den := by exact_mod_cast s.den_pos
  unfold load Fork.load
  rw [s.entry _ _ (Fork.mask_lt G r i)]
  exact ⟨mul_nonneg hn (by positivity),mul_le_of_le_one_right hn
    ((div_le_one hs).mpr (by exact_mod_cast h.column k i))⟩
theorem weight (k : ℕ) : 0≤tot s G w r k ∧ tot s G w r k≤1 := by
  exact ⟨Finset.sum_nonneg fun i _=>(h.subset k i).1,
    (Finset.sum_le_sum (s:=Finset.univ) fun i _=>(h.subset k i).2).trans h.live.sc.hw.2.le⟩
theorem positive : Range (field s G w r) s.sc := by
  have he:=h.clock_ok
  refine ⟨?_,?_,?_⟩
  · intro i hi
    unfold field
    rw [if_neg hi]
    split
    · exact (h.weight _).1
    · exact (cross_bounds G (fun j=>(h.subset _ j).1) (fun j=>(h.subset _ j).1)).1
  · simp only [field,if_neg (by decide : ¬20<20),↓reduceIte]
    split <;> rw [abs_le] <;> constructor <;> linarith only [he.1,he.2]
  · intro ht
    simpa [field,ht] using he.1

theorem both (b : Bool) (v : V) :
    load s G w r (side (!b)) v + load s G w r (side b) v=w v := by
  have ht:=(h.code v).2.2.1
  have eq : ((s.den-s.x[s.rank (Fork.mask G r v)]?.getD 0:ℕ):ℝ)=
      (s.den:ℝ)-s.x[s.rank (Fork.mask G r v)]?.getD 0 := Nat.cast_sub ht
  have hp : (s.den:ℝ)≠0 := by exact_mod_cast s.den_pos.ne'
  cases b <;> simp only [load,Fork.load,s.entry _ _ (Fork.mask_lt G r v)] <;>
    norm_num [Chart.column,Chart.part,side,eq] <;> field_simp <;> ring

def u0 (s : Chart) (G : SimpleGraph V) (w : V→ℝ) (r : ℕ→V) (b : Bool) :=
  2*tot s G w r (side b)-1
theorem split (b : Bool) : Split w (load s G w r (side (!b))) (load s G w r (side b))
    (u0 s G w r b) := by
  refine ⟨h.subset _,h.subset _,h.both b,?_,?_⟩
  · have he:=congrArg (fun f:V→ℝ=>∑ i,f i) (funext (h.both b))
    dsimp only at he
    rw [Finset.sum_add_distrib,h.live.sc.hw.2] at he
    unfold u0 tot Fork.tot load
    linarith only [he]
  · unfold u0;change tot s G w r (side b)=_;ring

theorem either : ∃ b, 0≤u0 s G w r b := by
  by_cases hu:0≤u0 s G w r true
  · exact ⟨true,hu⟩
  refine ⟨false,?_⟩
  have ht:tot s G w r (side false)=(1-u0 s G w r true)/2:=(h.split true).mass
  rw [u0,ht]
  linarith
end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.limits
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.code
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.clock_ok
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.column
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.subset
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.weight
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.positive
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.both
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.split
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.either
