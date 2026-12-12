import PetersenStability.Labels

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


omit [Fintype V] in
theorem hit_nn (G : SimpleGraph V) (u v : V) : 0≤hit G u v := by
  unfold hit;split_ifs <;> norm_num

omit [Fintype V] in
theorem hit_le (G : SimpleGraph V) (u v : V) : hit G u v≤1 := by
  unfold hit;split_ifs <;> norm_num

namespace Encoding

variable {c : Centers G X Y x} (z : Encoding c ε) (p : Near G w X Y ε x y)


def slice (b : Bool) (j : Fin 4) := {u|z.word u=mark b j}
def cluster (b : Bool) (j : Fin 4) := restricted X (z.slice b j)

def proposal (b : Bool) : Family V
  | .inl j => z.cluster b j
  | .inr a => c.weight (decodeTag b a)

theorem proposal_x (b : Bool) (j : Fin 4) : z.proposal b (nearName j)=z.cluster b j := rfl
theorem proposal_y (b : Bool) (a : Angle) : z.proposal b (farName b a)=c.weight a := by
  unfold farName
  simp only [proposal,side_inverse.1]

theorem load_cluster (b : Bool) (j : Fin 4) : load (z.cluster b j)=z.coord b j :=
  vol_eq _ _

theorem single_debit (b : Bool) (a : Angle) (j : Fin 4) :
    debit G (z.proposal b) (nearName j) (farName b a) =
      av (c.weight a) (fun v=>av X (fun u=>
        ind (z.slice b j) u*(light (mark b j) a*(1-hit G u v)))) := by
  unfold debit
  rw [z.proposal_x,z.proposal_y]
  by_cases h : mark b j a.1=a.2
  · rw [if_pos ((p_edges.2.1 b j a).mpr h),vacancy_box]
    simp only [light,h,if_true,one_mul,cluster,av_ind]
  rw [if_neg (mt (p_edges.2.1 b j a).mp h)]
  simp [light,h,av]

theorem one_mark (b : Bool) (u : V) (f : Fin 4 → ℝ) (j : Fin 4)
    (h : u∈z.slice b j) :
    ∑i,ind (z.slice b i) u * f i=f j := by
  rw [sum_eq_single j]
  · rw [ind_in h,one_mul]
  · intro i _ ne
    have H : u∉z.slice b i := fun hi=>ne (marks b b i j
      ((show z.word u=mark b i from hi).symm.trans h)).2
    rw [ind_out H,zero_mul]
  · simp

theorem no_mark (b : Bool) (u : V) (f : Fin 4 → ℝ) (h : ∀j,u∉z.slice b j) :
    ∑i,ind (z.slice b i) u * f i=0 := by
  exact sum_eq_zero fun i _=>by rw [ind_out (h i),zero_mul]

theorem single_missing (b : Bool) (a : Angle) (u v : V) :
    (∑j, ind (z.slice b j) u*(light (mark b j) a*(1-hit G u v)))≤
      |hit G u v-light (z.word u) a| := by
  by_cases H : ∃j,u∈z.slice b j
  · obtain ⟨j,h⟩:=H
    rw [z.one_mark b u (fun i=>light (mark b i) a*(1-hit G u v)) j h,
        show z.word u=mark b j from h]
    unfold hit light
    split_ifs <;> norm_num
  push_neg at H
  rw [z.no_mark b u (fun i=>light (mark b i) a*(1-hit G u v)) H]
  exact abs_nonneg _

include p

theorem sum_missing (b : Bool) (a : Angle) :
    ∑j, debit G (z.proposal b) (nearName j) (farName b a)≤c.err z.word a := by
  simp only [z.single_debit]
  rw [←av_sum₂ (c.weight a) X univ
    (fun j v u=>ind (z.slice b j) u*(light (mark b j) a*(1-hit G u v)))]
  exact av_mono (c.weight_nn p a) fun v=>av_mono p.d.left fun u=>z.single_missing b a u v

theorem proposal_debt (b : Bool) : debt G (z.proposal b)≤160000*ε := by
  have K:=sum_le_sum (s:=univ) (fun a _=>z.sum_missing p b a)
  have E : (∑a,c.gap a)=2*(∑i,c.gap (plus i)) := by
    rw [both]
    simp only [c.gap_flip,two_mul]
  have F (a : Angle) : vacancy G (c.weight a) (c.weight (flip a))=c.gap a := by
    simp only [vacancy,load,c.weight_mass,Centers.gap,Centers.across]
  rw [debt_split G _ b]
  simp only [z.proposal_y,F]
  linarith only [K,E,c.gap_total p,z.error,p.ep]

end Encoding


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Encoding.single_missing
#print axioms L128.PetersenStability.Encoding.sum_missing
#print axioms L128.PetersenStability.Encoding.proposal_debt

