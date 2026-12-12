import Projection.Erase
import Projection.Frame710
import Projection.Frame711
import Projection.Frame810
import Projection.Frame811
import Projection.Level10
import Universal.Terminal

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal.Terminal

def byEdge (b : Bool) : ℝ := if b then 1 else 0
def R (i : ℕ) := erase 7 decode7 frame710 (graph h8 i)
def D (i : ℕ) := erase 8 decode8 frame810 (graph h9 i)
def F (i : ℕ) := erase 7 decode7 frame711 (graph h9 i)
def M (i : ℕ) := erase 8 decode8 frame811 (graph h10 i)

variable [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
theorem mean8 (w : V→ℝ) (A : ℕ→ℝ) :
    expect tf w start8 A = marginal 8 decode8 G w A := by
  unfold expect marginal
  congr 1; funext x
  obtain ⟨hl,σ,hσ⟩:=chosen tf start8 x
  rw [size8] at hl
  have he : Fits G (fun j=>x (σ j)) (edge (book8.get (representative tf start8 x))) := by
    intro i j
    rw [←beq_iff_eq.mp (each_iff.mp (each_iff.mp (each_iff.mp compare8 _ hl) i i.isLt) j j.isLt)]
    exact hσ i j
  rw [both_fit (τ:=Equiv.refl _) (σ:=σ) (adjacency_fits G x) he]
  exact congrArg A (beq_iff_eq.mp (each_iff.mp hash8 _ hl)).symm

theorem plain8 (w : V→ℝ) (A : ℕ→ℝ) :
    expect tf w start8 A = ∑ i ∈ Finset.range 410,(plain tf).P w i * A i := by
  rw [mean8]
  change _ = ∑ i ∈ Finset.range book8.size,(plain tf).P w i * A i
  rw [Chart.average]
  unfold marginal
  congr 1; funext x
  rw [identified8 (x:=x) (σ:=Equiv.refl _) (plain tf) (adjacency_fits G x)]

theorem edgeb :
    lawMean (Flags.productLaw w w) (fun z=>byEdge (decide (G.Adj z.1 z.2))) = Universal.density G w := by
  rw [←Operator.bit_mean]
  unfold Operator.edgeBit; simp [byEdge]

include hw in
theorem meanR (A : ℕ→ℝ) :
    expect tf w start8 (fun i=>charges A (fun _=>1) (R i))=8*marginal 7 decode7 G w A := by
  have h:=erase_one (D:=decode7) tf hw start8 A design710
  norm_num at h
  exact h

include hw in
theorem meanD (A : ℕ→ℝ) :
    expect tf w level9 (fun i=>charges A (fun _=>1) (D i))=9*expect tf w start8 A := by
  rw [mean8]
  have h:=erase_one (D:=decode8) tf hw level9 A design810
  norm_num at h
  exact h

include hw in
theorem meanF (A : ℕ→ℝ) :
    expect tf w level9 (fun i=>charges A byEdge (F i)) =
      72*marginal 7 decode7 G w A*Universal.density G w := by
  have h:=erase_two (D:=decode7) tf hw level9 A byEdge design711
  rw [edgeb] at h
  norm_num at h
  exact h

include hw in
theorem meanM (A : ℕ→ℝ) :
    expect tf w level10 (fun i=>charges A (fun _=>1) (M i))=90*expect tf w start8 A := by
  rw [mean8]
  have h:=erase_two (D:=decode8) tf hw level10 A (fun _=>1) design811
  rw [lawMean_const (Flags.product_normalized hw hw)] at h
  norm_num at h
  exact h

include hw in
theorem meanME (A : ℕ→ℝ) :
    expect tf w level10 (fun i=>charges A byEdge (M i))=90*expect tf w start8 A*Universal.density G w := by
  rw [mean8]
  have h:=erase_two (D:=decode8) tf hw level10 A byEdge design811
  rw [edgeb] at h
  norm_num at h
  exact h

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.mean8
#print axioms L128.Bound23.Price.Projection.plain8
#print axioms L128.Bound23.Price.Projection.edgeb
#print axioms L128.Bound23.Price.Projection.meanR
#print axioms L128.Bound23.Price.Projection.meanD
#print axioms L128.Bound23.Price.Projection.meanF
#print axioms L128.Bound23.Price.Projection.meanM
#print axioms L128.Bound23.Price.Projection.meanME
