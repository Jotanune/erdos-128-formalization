import PetersenStability.Stars

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def mono (x y : ℝ) : ℝ := x*y+(1-x)*(1-y)
def mixed (s : Name → ℝ) := ∑i,∑j∈N i,mono (s i) (s j)
def unit (b : Bool) : ℝ := if b then 1 else 0
def update (s : Name → ℝ) (i : Name) (t : ℝ) (j : Name) := if j=i then t else s j

theorem cube (s : Name → ℝ) (i : Name) :
    mixed s=(1-s i)*mixed (update s i 0)+s i*mixed (update s i 1) := by
  unfold mixed
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have ne := (mem_N.mp hk).ne
  by_cases a : j=i
  · subst j
    simp [update,ne.symm,mono]
    ring
  by_cases b : k=i
  · subst k
    simp [update,a,mono]
    ring
  simp [update,a,b,mono]
  ring

theorem exact_edge (f : Colour) (i j : Name) :
    mono (unit (f i)) (unit (f j))=((if f i=f j then 1 else 0 : ℕ):ℝ) := by
  cases h:f i <;> cases l:f j <;> norm_num [mono,unit,h,l]

theorem exact_cost (f : Colour) : mixed (unit ∘ f)=(countMono f:ℝ) := by
  simp only [mixed,Function.comp_apply,exact_edge,countMono,Nat.cast_sum]

theorem single_flip {f g : Colour} (i : Name) (eq : ∀j,j≠i→f j=g j) (ne : f i≠g i) :
    8≤countMono f ∨ 8≤countMono g := by
  by_contra! h
  obtain ⟨s,b,hs⟩:=minimum_star _ h.1
  obtain ⟨t,c,ht⟩:=minimum_star _ h.2
  refine ne ((hs i).trans ((stars.2.1 s b t c i ?_).trans (ht i).symm))
  exact fun a h=> (hs a).symm.trans ((eq a h).trans (ht a))

theorem discrete_bound (f : Colour) : 6≤countMono f := by
  rcases le_or_gt 8 (countMono f) with h|h
  · omega
  obtain ⟨s,b,hs⟩:=minimum_star f h
  rw [funext hs,stars.1]

def Inside (q : Name → ℝ) := ∀a,0≤q a ∧ q a≤1

theorem corner {s : Name → ℝ} (h : Inside s) (i : Name)
    (rest : ∀j,j≠i→s j=0 ∨ s j=1) :
    6+2*min (s i) (1-s i) ≤ mixed s := by
  let f (b : Bool) (a : Name) := if a=i then b else decide (s a=1)
  have E (b : Bool) : update s i (unit b)=unit ∘ f b := by
    funext a
    by_cases q:a=i
    · simp [f,q,update]
    rcases rest a q with e|e <;> simp [f,q,update,unit,e]
  have F : update s i 0=unit ∘ f false:=E false
  have T : update s i 1=unit ∘ f true:=E true
  rw [cube s i,F,T,exact_cost,exact_cost]
  have d:=(h i).1
  have e:=sub_nonneg.mpr (h i).2
  have L (b : Bool) : (6:ℝ)≤countMono (f b) := by exact_mod_cast discrete_bound _
  rcases single_flip (f:=f false) (g:=f true) i (fun j hj=>by simp [f,hj]) (by simp [f])
    with k|k
  · have K : (8:ℝ)≤countMono (f false) := by exact_mod_cast k
    linarith only [mul_le_mul_of_nonneg_left K e,mul_le_mul_of_nonneg_left (L true) d,
      min_le_right (s i) (1-s i)]
  have K : (8:ℝ)≤countMono (f true) := by exact_mod_cast k
  linarith only [mul_le_mul_of_nonneg_left K d,mul_le_mul_of_nonneg_left (L false) e,
    min_le_left (s i) (1-s i)]


end
end L128.PetersenStability
#print axioms L128.PetersenStability.cube
#print axioms L128.PetersenStability.exact_cost
#print axioms L128.PetersenStability.corner

