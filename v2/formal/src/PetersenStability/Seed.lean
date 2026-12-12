import PetersenStability.Spectrum

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


abbrev Family (V : Type*) := Name → V → ℝ
def load (f : V → ℝ) : ℝ := ∑v,f v
def cover (U : Family V) (u : V) := ∑a,U a u

def vacancy (G : SimpleGraph V) (f g : V → ℝ) := load f * load g - interaction G f g

def debit (G : SimpleGraph V) (U : Family V) (a b : Name) : ℝ :=
  if petersen.Adj a b then vacancy G (U a) (U b) else 0

def debt (G : SimpleGraph V) (U : Family V) := ∑a,∑b,debit G U a b

def unfilled (U : Family V) := 1-∑a,load (U a)

/-- Initial classes may already be fractional assignments. The missing
edges are counted in both directions. -/
structure Seed (G : SimpleGraph V) (w : V → ℝ) where
  U : Family V
  nn : ∀a v,0≤U a v
  sub : ∀v,cover U v≤w v
  size : ∀a,|load (U a)-1/10|≤1/100000
  miss : debt G U≤2/100000000
  budget : unfilled U + 25*debt G U ≤1/2000000

theorem vacancy_rev (G : SimpleGraph V) (f g : V → ℝ) : vacancy G f g=vacancy G g f := by
  unfold vacancy
  rw [interaction_symm,mul_comm]

theorem vacancy_nn (G : SimpleGraph V) {f g : V → ℝ} (hf : ∀u,0≤f u) (hg : ∀u,0≤g u) :
    0≤vacancy G f g := sub_nonneg.mpr (interaction_cap G hf hg rfl rfl)

theorem vacancy_row (G : SimpleGraph V) (f g : V → ℝ) :
    vacancy G f g=av f (fun u=>load g-weightedDegree G g u) := by
  rw [av_sub,av_const (show (∑u,f u)=load f from rfl),Near.mean]
  rfl

theorem vacancy_box (G : SimpleGraph V) (f g : V → ℝ) :
    vacancy G f g=av g (fun z=>av f (fun u=>1-hit G u z)) := by
  rw [vacancy_rev,vacancy_row]
  congr 1
  funext z
  rw [av_sub,av_const (show (∑u,f u)=load f from rfl),mul_one]
  rw [←hit_mass]
  congr 1
  apply sum_congr rfl
  intro u _
  simp only [hit,G.adj_comm]

theorem debit_rev (G : SimpleGraph V) (U : Family V) (a b : Name) :
    debit G U a b=debit G U b a := by
  unfold debit
  rw [vacancy_rev]
  simp only [petersen.adj_comm]

theorem debit_nn (G : SimpleGraph V) {U : Family V} (h : ∀a v,0≤U a v) (a b : Name) :
    0≤debit G U a b := by
  unfold debit
  split_ifs
  · exact vacancy_nn _ (h a) (h b)
  exact le_rfl

theorem debit_le (G : SimpleGraph V) {U : Family V} (h : ∀a v,0≤U a v) (a b : Name) :
    debit G U a b ≤ debt G U :=
  le_trans (single_le_sum (s:=univ) (f:=debit G U a) (fun b _=>debit_nn G h a b) (mem_univ b))
    (single_le_sum (s:=univ) (f:=fun a=>∑b,debit G U a b)
      (fun a _=>sum_nonneg fun b _=>debit_nn G h a b) (mem_univ a))


end
end L128.PetersenStability
#print axioms L128.PetersenStability.vacancy_row
#print axioms L128.PetersenStability.vacancy_box
#print axioms L128.PetersenStability.debit_rev
#print axioms L128.PetersenStability.debit_le

