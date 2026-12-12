import Balance.Main
import Selection.Corollaries

namespace L128.Balance
open Erdos128 L128.Universal L128.Universal.Fill Finset
noncomputable section
set_option warningAsError true
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}

/-- The fixed-mass law, with the two partition inequalities discharged. -/
theorem selection (tf : TriangleFree G)
    (hn : ∀ v, 0 ≤ H v) (hm : ∑ v,H v=M) (hp : 0<M) (ha : 0≤a) (hu : a≤M) :
    Model G H a (a/M) (8*a^3/(27*M)) :=
  Selection.selection partitions tf hn hm hp ha hu

theorem linear_selection (tf : TriangleFree G)
    (hn : ∀ v,0 ≤ H v) (hm : ∑ v,H v=M) (hp : 0<M) (ha : 0≤a) (hu : a≤M)
    (c : V→ℝ) : ∃ f, PhysicalPortion H a f ∧
      energy G f+(∑ v,f v*c v) ≤ 8*a^3/(27*M)+(a/M)*(∑ v,H v*c v) :=
  Selection.linear_selection partitions tf hn hm hp ha hu c

theorem cut_selection (tf : TriangleFree G)
    {w X Y : V→ℝ} {t y : ℝ} (hx : ∀ v,0 ≤ X v) (hy : ∀ v,0 ≤ Y v)
    (hw : ∀ v,X v+Y v=w v) (hm : ∑ v,X v=1/2-t) (hn : ∑ v,Y v=y)
    (ht : 0 ≤ t) (he : y=1/2+t) :
    ∃ f, PhysicalHalf w f ∧
      energy G f ≤ energy G X+(t/y)*interaction G X Y+8*t^3/(27*y) ∧
      2*y*(energy G Y+energy G f) ≤
        energy G X+energy G Y+2*energy G w*t+16/27*t^3 :=
  Selection.cut_selection partitions tf hx hy hw hm hn ht he

end
end L128.Balance
#check L128.Balance.selection
#print axioms L128.Balance.selection
#print axioms L128.Balance.linear_selection
#print axioms L128.Balance.cut_selection
