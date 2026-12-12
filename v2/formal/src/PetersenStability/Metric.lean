import PetersenStability.Recognize

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem ten_total (t : ℝ) : ∑ _ : Name,t=10*t := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  have E : Fintype.card Name=10 := by decide +kernel
  rw [E]
  norm_num

theorem load_nn (h : ∀u,0≤A u) : 0≤load A := sum_nonneg fun u _=>h u

theorem load_le {f g : V → ℝ} (h : ∀u,f u≤g u) : load f≤load g :=
  sum_le_sum fun u _=>h u

theorem cover_load (U : Family V) : load (cover U)=∑a, load (U a) := by
  unfold load cover
  exact sum_comm

theorem interaction_box (G : SimpleGraph V) (f g : V → ℝ) :
    interaction G f g=av g (fun z=>av f (fun u=>hit G u z)) := by
  have K:=vacancy_box G f g
  simp only [av_sub,av_const (f:=f) rfl,mul_one,av_const (f:=g) rfl,vacancy,load] at K
  linarith only [K]

theorem interaction_nn (G : SimpleGraph V) {f g : V → ℝ} (hf : ∀u,0≤f u) (hg : ∀u,0≤g u) :
    0≤ interaction G f g := by
  rw [interaction_box]
  exact av_nn hg fun z=>av_nn hf fun u=>hit_nn _ _ _

def damage (G : SimpleGraph V) (U : Family V) (a b : Name) : ℝ :=
  if petersen.Adj a b then vacancy G (U a) (U b) else interaction G (U a) (U b)

def edit (G : SimpleGraph V) (U : Family V) := ∑a,∑b,damage G U a b

def Coupling (w : V → ℝ) (U : Family V) :=
  (∀ a v,0≤U a v) ∧ (∀v,cover U v=w v) ∧ (∀a,load (U a)=1/10)

def edits (G : SimpleGraph V) (w : V → ℝ) := {e | ∃U,Coupling w U ∧ edit G U=e}

def dOne (G : SimpleGraph V) (w : V → ℝ) := sInf (edits G w)

theorem edit_box (G : SimpleGraph V) (U : Family V) (a b : Name) :
    damage G U a b = av (U a) (fun u=>av (U b) (fun v=>
      |hit G u v-hit petersen a b|)) := by
  rw [av_comm (U a) (U b)]
  unfold damage
  by_cases h : petersen.Adj a b
  · rw [if_pos h,vacancy_box]
    congr 1
    funext v
    congr 1
    funext u
    rw [show hit petersen a b=1 by simp [hit,h],abs_of_nonpos (sub_nonpos.mpr (hit_le G u v))]
    ring
  rw [if_neg h,interaction_box]
  simp only [show hit petersen a b=0 by simp [hit,h],sub_zero,abs_of_nonneg (hit_nn _ _ _)]

theorem debt_nn (G : SimpleGraph V) {U : Family V} (h : ∀a v,0≤U a v) :
    0≤debt G U := sum_nonneg fun a _=>sum_nonneg fun b _=>debit_nn G h a b

theorem debt_edit (G : SimpleGraph V) {U : Family V} (h : ∀a v,0≤U a v) :
    debt G U≤edit G U := by
  refine sum_le_sum fun a _=>sum_le_sum fun b _=>?_
  unfold debit damage
  split_ifs
  · exact le_rfl
  exact interaction_nn _ (h a) (h b)

theorem edits_inhabited (G : SimpleGraph V) (hw : Normalized w) : (edits G w).Nonempty := by
  let U : Family V := fun _ v=>w v/10
  refine ⟨_,U,⟨fun _ v=>div_nonneg (hw.1 v) (by norm_num),?_,?_⟩,rfl⟩
  · intro v
    unfold cover U
    rw [ten_total]
    ring
  intro a
  unfold load U
  rw [←sum_div,hw.2]

theorem edits_lower (G : SimpleGraph V) (w : V → ℝ) : 0∈lowerBounds (edits G w) := by
  rintro _ ⟨U,hU,rfl⟩
  exact (debt_nn G hU.1).trans (debt_edit G hU.1)

theorem dOne_nn (G : SimpleGraph V) (hw : Normalized w) : 0≤dOne G w :=
  le_csInf (edits_inhabited G hw) (edits_lower G w)

theorem dOne_le (G : SimpleGraph V) {U : Family V} (h : Coupling w U) :
    dOne G w≤edit G U :=
  csInf_le ⟨0,edits_lower G w⟩ (show edit G U∈edits G w from ⟨U,h,rfl⟩)

theorem seed_close (hw : Normalized w) (h : dOne G w≤1/100000000) :
    Nonempty (Seed G w) := by
  have q : sInf (edits G w)<2/100000000 := lt_of_le_of_lt h (by norm_num)
  obtain ⟨d,hd,dlo⟩:=exists_lt_of_csInf_lt (edits_inhabited G hw) q
  obtain ⟨U,u,rfl⟩:=hd
  have K : debt G U≤2/100000000 := (debt_edit G u.1).trans dlo.le
  refine ⟨U,u.1,fun v=>(u.2.1 v).le,fun a=>by rw [u.2.2];norm_num,K,?_⟩
  unfold unfilled
  simp only [u.2.2,ten_total]
  linarith only [K]


end
end L128.PetersenStability
#print axioms L128.PetersenStability.ten_total
#print axioms L128.PetersenStability.edit_box
#print axioms L128.PetersenStability.dOne_nn
#print axioms L128.PetersenStability.seed_close

