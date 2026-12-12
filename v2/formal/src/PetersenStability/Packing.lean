import PetersenStability.Projective

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


structure Packing (G : SimpleGraph V) (X Y : V → ℝ) (x : ℝ) where
  centers : Finset V
  near : V → V
  valid : ∀u∈centers,u∈good G X Y x
  apart : ∀u∈centers,∀v∈centers,u≠v → 1/50<pd G X x u v
  stays : ∀v,near v∈centers
  close : ∀v∈good G X Y x,pd G X x (near v) v≤1/50
  best : ∀v u,u∈centers → pd G X x (near v) v≤pd G X x u v

namespace Near

variable (p : Near G w X Y ε x y)
include p


theorem packing : Nonempty (Packing G X Y x) := by
  let ok (C : Finset V) := (∀u∈C,u∈good G X Y x) ∧
      (∀u∈C,∀v∈C,u≠v → 1/50<pd G X x u v)
  let family := univ.filter ok
  have em : (∅ : Finset V)∈family := by simp [family,ok]
  obtain ⟨C,hC,hmax⟩ := exists_max_image family Finset.card ⟨_,em⟩
  have hc : ok C := (mem_filter.mp hC).2
  have cover (v : V) (hv : v∈good G X Y x) : ∃u∈C,pd G X x u v≤1/50 := by
    by_contra! h
    have vn : v∉C := by
      intro hi
      have hh := h v hi
      rw [pd_diag] at hh
      norm_num at hh
    have hr : insert v C∈family := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|e
        · exact hv
        exact hc.1 u e
      · intro a ha b hb ne
        rcases mem_insert.mp ha with rfl|e <;> rcases mem_insert.mp hb with rfl|f
        · exact (ne rfl).elim
        · rw [pd_symm];exact h b f
        · exact h a e
        exact hc.2 a e b f ne
    have q := hmax _ hr
    rw [card_insert_of_notMem vn] at q
    omega
  obtain ⟨v,hv,-⟩ := vol_exists (lt_of_lt_of_le (by norm_num) p.many)
  obtain ⟨a,ha,-⟩ := cover v hv
  choose f hf hmin using fun z => exists_min_image C (fun u=>pd G X x u z) ⟨a,ha⟩
  refine ⟨C,f,hc.1,hc.2,hf,?_,hmin⟩
  intro z hz
  obtain ⟨u,hu,hu'⟩ := cover z hz
  exact (hmin z u hu).trans hu'

end Near

namespace Packing

variable (b : Packing G X Y x)

def part (c : V) := {v | v∈good G X Y x ∧ b.near v=c}

theorem partition (v : V) :
    ∑ c ∈ b.centers,ind (b.part c) v=ind (good G X Y x) v := by
  rw [sum_eq_single_of_mem (b.near v) (b.stays v)]
  · simp [ind,part]
  intro c _ h
  exact ind_out (show v∉b.part c from fun g=>h g.2.symm)

theorem volumes : ∑ c ∈ b.centers,vol Y (b.part c)=vol Y (good G X Y x) := by
  rw [show (∑ c ∈ b.centers,vol Y (b.part c))=
    av Y (fun v=>∑ c ∈ b.centers,ind (b.part c) v) from
    (av_sum Y b.centers (fun c=>ind (b.part c))).symm]
  simp only [b.partition,vol]

theorem keeps (p : Near G w X Y ε x y) {c : V} (hc : c∈b.centers) :
    178/1000≤vol Y (b.part c) := by
  refine (p.inner_vol (b.valid c hc)).trans (vol_mono p.d.right ?_)
  intro v hv
  have h : pd G X x c v≤1/100 := hv.2
  refine ⟨hv.1,?_⟩
  by_contra ne
  have H := p.pd_tri (b.near v) v c
  rw [pd_symm G X x v c] at H
  linarith only [h,b.best v c hc,H,b.apart _ (b.stays v) _ hc ne]

end Packing


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.packing
#print axioms L128.PetersenStability.Packing.volumes
#print axioms L128.PetersenStability.Packing.keeps

