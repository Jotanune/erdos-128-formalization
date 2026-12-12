import Colours.Windows
import Colours.Prefix

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

variable {θ : V → ℝ}

def sideG (T : ℕ → Panel) (v : View) : Due :=
  plain ((T v.key4).obs (v.label 4 0) (v.label 5 0) (v.edge 4 5))
def sizeG (T : ℕ → Band) (v : View) : Due :=
  plain ((T v.key5).obs (v.label 5 0))

def sideV (T : ℕ → ℕ → Panel) (v : View) : Due :=
  let cost := fun (r:ℕ) (i:Fin 3)=>
    (T v.key3 (r+i.val)).obs (v.label 3 i) (v.label 4 i) (v.edge 3 4)
  ⟨cost 3 0+cost 3 1+cost 3 2,cost 0 0+cost 0 1+cost 0 2⟩
def sizeV (T : ℕ → ℕ → Band) (v : View) : Due :=
  let cost := fun (r:ℕ) (i:Fin 3)=> (T v.key4 (r+i.val)).obs (v.label 4 i)
  ⟨cost 3 0+cost 3 1+cost 3 2,cost 0 0+cost 0 1+cost 0 2⟩

theorem sideG_earns (h : Setting G w A χ θ p B) (T : ℕ → Panel) :
    Earns w p χ θ B (sideG T) := by
  apply after4 h
  intro a b c d
  simp (disch := decide) only [bill,sideG,pay_plain,Panel.cast,label_real,edge_real,
    six_0,six_1,six_2,six_3,six_4,six_5,fixed_4 (g:=a)]
  apply Panel.earns _ h

theorem sizeG_earns (h : Setting G w A χ θ p B) (T : ℕ → Band) :
    Earns w p χ θ B (sizeG T) := by
  apply after5 h
  intro a b c d e
  simp only [bill,sizeG,pay_plain,Band.cast,label_real,six_0,six_1,six_2,six_3,six_4,six_5,fixed_5 (g:=a)]
  apply Band.earns _ h

theorem sideV_earns (h : Setting G w A χ θ p B) (T : ℕ → ℕ → Panel) :
    Earns w p χ θ B (sideV T) := by
  apply after3 h
  intro a b c
  simp (disch := decide) only [bill,sideV,Due.pay,Int.cast_add,Panel.cast,label_real,
    edge_real,six_0,six_1,six_2,six_3,six_4,six_5,fixed_3 (g:=a),lawMean_const h.norm]
  simp only [lawMean_add,lawMean_smul]
  obtain ⟨hl,hu⟩:=h.profile.range a.1
  apply add_nonneg
  · apply mul_nonneg (sub_nonneg.mpr hu)
    exact add_nonneg (add_nonneg (Panel.earns _ h _ _) (Panel.earns _ h _ _)) (Panel.earns _ h _ _)
  · apply mul_nonneg hl
    exact add_nonneg (add_nonneg (Panel.earns _ h _ _) (Panel.earns _ h _ _)) (Panel.earns _ h _ _)

theorem sizeV_earns (h : Setting G w A χ θ p B) (T : ℕ → ℕ → Band) :
    Earns w p χ θ B (sizeV T) := by
  apply after4 h
  intro a b c d
  simp only [bill,sizeV,Due.pay,Int.cast_add,Band.cast,label_real,
    six_0,six_1,six_2,six_3,six_4,six_5,fixed_4 (g:=a),lawMean_const h.norm]
  simp only [lawMean_add,lawMean_smul]
  obtain ⟨hl,hu⟩:=h.profile.range a.1
  apply add_nonneg
  · apply mul_nonneg (sub_nonneg.mpr hu)
    exact add_nonneg (add_nonneg (Band.earns _ h _) (Band.earns _ h _)) (Band.earns _ h _)
  · apply mul_nonneg hl
    exact add_nonneg (add_nonneg (Band.earns _ h _) (Band.earns _ h _)) (Band.earns _ h _)

end
end L128.Colours
#print axioms L128.Colours.sideG_earns
#print axioms L128.Colours.sizeG_earns
#print axioms L128.Colours.sideV_earns
#print axioms L128.Colours.sizeV_earns
