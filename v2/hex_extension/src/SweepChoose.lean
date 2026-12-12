import SweepPrefix
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

def initial (A : R→ℝ) (r : R):=∑ i∈univ.filter (·<r), A i
def inclusive (A : R→ℝ) (r : R):=∑ i∈univ.filter (·≤r), A i

theorem include_rank (A : R→ℝ) (r : R) : inclusive A r=initial A r+A r:=by
  have eq : univ.filter (·≤r) = insert r (univ.filter (·<r)):=by
    ext i
    simp [le_iff_eq_or_lt]
  unfold inclusive initial
  rw [eq,sum_insert (by simp),add_comm]

theorem choose {A : R→ℝ} (a : ∀ i,0≤A i) {s : ℝ} (pos : 0≤s) (cap : s≤amount A) :
    ∃ u:R→ℝ,Prefix u ∧ amount (head A u)=s:=by
  rcases pos.eq_or_lt with e|lo
  · exact ⟨0,prefix_zero,by simp [e.symm]⟩
  let T:=univ.filter (fun r=>s≤ inclusive A r)
  have ex : (univ : Finset R).Nonempty:=by
    by_contra no
    have hu : (univ : Finset R)=∅:=not_nonempty_iff_eq_empty.mp no
    rw [amount,hu,sum_empty] at cap
    exact lo.not_ge cap
  have active : T.Nonempty:=by
    obtain ⟨r,_,top⟩:=exists_max_image _ id ex
    have eq : univ.filter (·≤r) = univ:=filter_true_of_mem fun i h=>top i h
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,by rwa [inclusive,eq]⟩⟩
  obtain ⟨r,hit,first⟩:=exists_min_image _ id active
  have bound : s≤ initial A r+A r:=(mem_filter.mp hit).2.trans_eq (include_rank A r)
  have previous : initial A r<s:=by
    rcases (univ.filter (·<r)).eq_empty_or_nonempty with h|h
    · rw [initial,h,sum_empty];exact lo
    obtain ⟨u,good,top⟩:=exists_max_image _ id h
    have less : u<r:=(mem_filter.mp good).2
    have eq : univ.filter (·<r) = univ.filter (·≤u):=by
      ext i
      exact ⟨fun z=>mem_filter.mpr ⟨mem_univ _,top i z⟩,
        fun z=>mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp z).2 less⟩⟩
    by_contra! hprev
    rw [initial,eq] at hprev
    exact less.not_ge (first u (mem_filter.mpr ⟨mem_univ _,hprev⟩))
  have p : 0<A r:=by linarith
  let x:=(s-initial A r)/A r
  have ok : 0≤x ∧ x≤1:=⟨div_nonneg (sub_nonneg.mpr previous.le) (a _),
    (div_le_one p).mpr (by linarith)⟩
  refine ⟨stroke r x,stroke_ok r x ok,?_⟩
  rw [stroke_size]
  change initial A r+A r*((s-initial A r)/A r)=s
  rw [mul_div_cancel₀ _ p.ne']
  ring

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.include_rank
#print axioms SparseHalfSuite.Graphon.Third.Sweep.choose
