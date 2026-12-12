import PetersenStability.Hamming

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem three_sum (a : ℝ) : ∑ _ : Fin 3,a=3*a := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  norm_num

theorem bias_same (hx : ∑u,X u=x) (τ : V → Pattern) (a : Angle) :
    |total X τ a-x/2|=|total X τ (plus a.1)-x/2| := by
  obtain ⟨i,b⟩:=a
  cases b
  · rfl
  change |total X τ (flip (plus i))-x/2|=|total X τ (plus i)-x/2|
  rw [flip_total hx,show x-total X τ (plus i)-x/2=-(total X τ (plus i)-x/2) by ring,
      abs_neg]

namespace Encoding

variable {c : Centers G X Y x} (z : Encoding c ε) (p : Near G w X Y ε x y)


def atom (s : Pattern) := vol X {u|z.word u=s}
def nearest (s : Pattern) := min (z.atom s) (z.atom (negword s))
def distance (s : Pattern) (u : V) := ham s (z.word u)

include p

theorem atom_nn (s : Pattern) : 0≤z.atom s := vol_nn p.d.left _

theorem pair_weight (s : Pattern) : z.atom s + z.atom (negword s) ≤x := by
  have E (u : V) : ind {b|z.word b=s} u + ind {b|z.word b=negword s} u≤1 := by
    have ne : s≠negword s := by
      intro h
      have q := congrFun h 0
      cases a:s 0 <;> simp [negword,a] at q
    by_cases h : z.word u=s
    · simp [ind,h,ne]
    simp only [ind_out (show u∉{b|z.word b=s} from h),zero_add,ind_le]
  have k:=av_mono p.d.left E
  rw [av_add,av_const p.d.first,mul_one] at k
  exact k

theorem nearest_cap (s : Pattern) : z.nearest s≤x/2 := by
  unfold nearest
  linarith only [z.pair_weight p s,min_le_left (z.atom s) (z.atom (negword s)),
    min_le_right (z.atom s) (z.atom (negword s))]

theorem distance_cost (s : Pattern) :
    av X (z.distance s)≤3*x/2+870000*ε := by
  have h (i : Fin 3) : total X z.word (avoid s i) ≤ x/2+|total X z.word (plus i)-x/2| := by
    have H:=le_abs_self (total X z.word (avoid s i)-x/2)
    rw [bias_same p.d.first] at H
    change total X z.word (avoid s i)-x/2≤|total X z.word (plus i)-x/2| at H
    linarith only [H]
  have E:=sum_le_sum (s:=univ) (fun i _=>h i)
  rw [sum_add_distrib,three_sum] at E
  have Eq : av X (z.distance s)=∑ i,total X z.word (avoid s i) :=
    av_sum X univ (fun i u=>light (z.word u) (avoid s i))
  linarith only [Eq,E,z.bias]

theorem quota (s : Pattern) :
    ∃A : V → ℝ, (∀u,0≤A u ∧ A u≤X u) ∧ (∑u,A u)=x/2 ∧
       av A (z.distance s)≤x/2-z.nearest s+870000*ε := by
  obtain ⟨A,hA,hM,t,ht,h⟩:=best_four p.d.left p.d.first (half_pos p.xp).le
    (half_le_self p.xp.le) (z.distance s) (fun u=>ham_levels s (z.word u))
  refine ⟨A,hA,hM,?_⟩
  rw [h]
  rcases ht with rfl|rfl|rfl|rfl
  · simp only [distance,ham0,av_const p.d.first]
    linarith only [z.nearest_cap p s,p.ep]
  · have E : (fun u=>max (1-z.distance s u) 0)=ind {u|z.word u=s} :=
      by funext u; simp [distance,ham1,ind]
    rw [E]
    change 1*(x/2)-z.atom s≤_
    linarith only [show z.nearest s≤z.atom s from min_le_left _ _,p.ep]
  · have E : (fun u=>max (2-z.distance s u) 0)=
        (fun u=>2-z.distance s u+ind {u|z.word u=negword s} u) :=
      by funext u; simp [distance,ham2,ind]
    rw [E,av_add,av_sub,av_const p.d.first]
    change 2*(x/2)-(x*2-av X (z.distance s)+z.atom (negword s))≤_
    linarith only [show z.nearest s≤z.atom (negword s) from min_le_right _ _,z.distance_cost p s]
  have E : (fun u=>max (3-z.distance s u) 0)=(fun u=>3-z.distance s u) :=
    funext fun u=>ham3 s (z.word u)
  rw [E,av_sub,av_const p.d.first]
  linarith only [z.distance_cost p s,z.nearest_cap p s]

end Encoding


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Encoding.nearest_cap
#print axioms L128.PetersenStability.Encoding.quota

