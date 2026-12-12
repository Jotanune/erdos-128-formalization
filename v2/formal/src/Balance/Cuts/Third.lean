import Balance.Space
import Erdos128.PureProfiles

/- Fractional form of the balanced partition test of Balogh, Clemen and
Lidický, Lemma 5.2. A,B,C are disjoint contributions already placed
into independent classes. H is the residual weight. We require no
integrality or strict positivity of any vertex weight. -/
namespace L128.Balance.Cuts
open Erdos128
noncomputable section
set_option maxHeartbeats 700000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w A B C H : V → ℝ}

def mass (a : V → ℝ) := ∑ i,a i
def quota (a h : V → ℝ) := (1/3-mass a)/mass h
def fill (a h : V → ℝ) := fun i => a i + quota a h * h i
def slack (a : V → ℝ) := 1-3*mass a
def contribution (G : SimpleGraph V) (a h : V → ℝ) :=
  12*interaction G a h*slack a*mass h + 4*energy G h*slack a*slack a

structure Piece (G : SimpleGraph V) (a : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ a i
  cap : mass a ≤ 1/3
  empty : energy G a = 0

theorem Piece.over (ha : Piece G A) (hn : ∀ i, 0 ≤ H i) (hp : 0 < mass H) :
    (∀ i, 0 ≤ fill A H i) ∧ mass (fill A H)=1/3 ∧
    36*(mass H)^2*energy G (fill A H)=contribution G A H := by
  refine ⟨fun i => add_nonneg (ha.nn i)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.cap) hp.le) (hn i)),?_,?_⟩
  · unfold fill
    rw [mass,Finset.sum_add_distrib,← Finset.mul_sum]
    change mass A+quota A H*mass H=1/3
    rw [quota,div_mul_cancel₀ _ hp.ne']
    ring
  · unfold fill
    rw [energy_affine,ha.empty,quota,contribution,slack]
    field_simp
    ring

theorem thirds (hw : Normalized w) (hn : ¬Three G w)
    (ha : Piece G A) (hb : Piece G B) (hc : Piece G C) (hh : ∀ i, 0 ≤ H i)
    (h : ∀ i,A i+B i+C i+H i=w i) :
    0 ≤ contribution G A H+contribution G B H+contribution G C H-mass H*mass H := by
  have hm : mass A+mass B+mass C+mass H=1 := by
    unfold mass
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp only [h,hw.2]
  rcases le_or_gt (mass H) 0 with hz|hp
  · have he : mass H=0 := le_antisymm hz (Finset.sum_nonneg fun i _ => hh i)
    have h₁ : slack A=0 := by unfold slack; linarith only [hm,he,ha.cap,hb.cap,hc.cap]
    have h₂ : slack B=0 := by unfold slack; linarith only [hm,he,ha.cap,hb.cap,hc.cap]
    have h₃ : slack C=0 := by unfold slack; linarith only [hm,he,ha.cap,hb.cap,hc.cap]
    simp [contribution,h₁,h₂,h₃,he]
  have hq : quota A H+quota B H+quota C H=1 := by
    unfold quota
    rw [← add_div,← add_div,div_eq_iff hp.ne']
    linarith only [hm]
  obtain ⟨hA,A1,AC⟩ := ha.over hh hp
  obtain ⟨hB,B1,BC⟩ := hb.over hh hp
  obtain ⟨hC,C1,CC⟩ := hc.over hh hp
  have join (i : V) : fill A H i+fill B H i+fill C H i=w i := by
    unfold fill
    linarith only [h i,congrArg (fun x : ℝ => x*H i) hq]
  have hcost : 1/36 < energy G (fill A H)+energy G (fill B H)+energy G (fill C H) :=
    lt_of_not_ge (fun he => hn ⟨_,_,_,fun i => ⟨hA i,hB i,hC i,join i⟩,A1,B1,C1,he⟩)
  have he := mul_le_mul_of_nonneg_left hcost.le (sq_nonneg (mass H))
  linarith only [AC,BC,CC,he]

end
end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.thirds

