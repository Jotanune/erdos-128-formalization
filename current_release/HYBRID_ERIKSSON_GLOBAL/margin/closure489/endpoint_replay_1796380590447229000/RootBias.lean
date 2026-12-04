import RootTrace
namespace CheapCutTwoRoots
variable {I : Type} [Fintype I]

def signF (A:I→I→ℝ) (b v:I) := 2*A b v-1
def defect (q:Law I) (A:I→I→ℝ) (b:I) := E2 q (fun v z=>A v z*(1-A b v-A b z))
def coverage (p:Law I) (A:I→I→ℝ) (z:I) := p.E (fun b=>A b z)
def biasH (p q:Law I) (A:I→I→ℝ) := p.E (fun b=>|q.E (signF A b)|)

theorem one_site (p:Law I) (f:I→ℝ) (k:I→ℝ) (k0:∀ v,0≤k v) (k1:∀ v,k v≤1) (r:ℝ) :
    |p.E (fun v=>f v*k v)-r*p.E k|≤p.E (fun v=>|f v-r|) := by
  have move : (p.E (fun v=>f v*k v)-r*p.E k)=p.E (fun v=>(f v-r)*k v) := by
    simp only [sub_mul,Law.sub,Law.scale]
  rw [move];apply (p.abs_le _).trans;apply p.mono;intro v
  rw [abs_mul,abs_of_nonneg (k0 v)]
  exact mul_le_of_le_one_right (abs_nonneg _) (k1 v)

theorem weighted_end (q:Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v) (f:I→ℝ) :
    E2 q (fun v z=>A v z*f z)=q.E (fun z=>degrees q A z*f z) ∧
    E2 q (fun v z=>A v z*f v)=q.E (fun z=>degrees q A z*f z) := by
  have hv : E2 q (fun v z=>A v z*f v)=q.E (fun z=>degrees q A z*f z) := by simp only [E2,Law.scaleR,degrees]
  refine ⟨?_,hv⟩
  rw [E2_swap q (fun v z=>A v z*f z)]
  exact (eq2 q (fun v z=>congrArg (fun u:ℝ=>u*f v) (sy z v))).trans hv

theorem defect_id (q:Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v) (b:I) :
    defect q A b=E2 q A-2*q.E (fun z=>degrees q A z*A b z) := by
  have id (v z:I) : A v z*(1-A b v-A b z)=A v z-A v z*A b v-A v z*A b z := by ring
  simp only [defect,id,E2_sub,(weighted_end q A sy (A b)).1,(weighted_end q A sy (A b)).2]
  ring

theorem defect_positive (q:Law I) (A:I→I→ℝ) (bit:∀ v z,A v z=0 ∨ A v z=1)
    (tr:∀ b v z,A b v*A b z*A v z=0) (b:I) : 0≤defect q A b := by
  apply q.nonneg;intro v;apply q.nonneg;intro z
  have h:=tr b v z
  rcases bit b v with h1|h1 <;> rcases bit b z with h2|h2 <;> rcases bit v z with h3|h3 <;> norm_num [h1,h2,h3] at *

theorem bias_estimate (p q:Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v)
    (bit:∀ v z,A v z=0 ∨ A v z=1) (tr:∀ b v z,A b v*A b z*A v z=0)
    {r ε:ℝ} (rp:0<r) (density:E2 q A=r) (dev:q.E (fun v=>|degrees q A v-r|)≤ε) :
    r*biasH p q A≤p.E (defect q A)+2*ε ∧
    p.E (defect q A)≤r*(1-2*q.E (coverage p A))+2*ε := by
  have a0 b z:0≤A b z := by rcases bit b z with h|h <;> simp [h]
  have a1 b z:A b z≤1 := by rcases bit b z with h|h <;> simp [h]
  have Δ b:=one_site q (degrees q A) (A b) (a0 b) (a1 b) r
  have mean b : q.E (signF A b)=2*q.E (A b)-1 := by change q.E (fun z=>2*A b z-1)=_; rw [q.sub,q.scale,q.const]
  have paid b := defect_id q A sy b
  simp only [density] at paid
  have bound b : r*|q.E (signF A b)|≤defect q A b+2*ε := by
    rw [←abs_of_pos rp,←abs_mul,mean]
    have pm := _root_.abs_le.mp ((Δ b).trans dev)
    apply _root_.abs_le.mpr
    constructor <;> nlinarith only [pm.1,pm.2,paid b,defect_positive q A bit tr b]
  have down b : defect q A b≤r-2*r*q.E (A b)+2*ε := by
    have d := (_root_.abs_le.mp ((Δ b).trans dev)).1
    nlinarith only [paid b,d]
  have eq:=p.swapE q A
  change p.E (fun b=>q.E (A b))=q.E (coverage p A) at eq
  have B:=p.mono bound
  have D:=p.mono down
  simp only [Law.scale,Law.add,Law.const,Law.sub,eq] at B D
  exact ⟨B,by nlinarith only [D]⟩
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.bias_estimate

