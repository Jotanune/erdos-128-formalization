import Curve.Taxes
import Selection.Main

/- External input reduced to the two finite unweighted partition
theorems. No extra quota premise is needed at any marked host. -/
namespace L128.Curve
open Erdos128 Universal Universal.Price
noncomputable section
set_option maxHeartbeats 1500000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w I D Z U : V → ℝ}
variable {t m B : ℝ}

theorem selected (bcl : Selection.Partitions.{u}) (tf : TriangleFree G) :
    SelectionLaw G := by
  intro H a M hn hm hp ha hu
  exact Selection.selection bcl tf hn hm hp ha hu

theorem profile_partitions (bcl : Selection.Partitions.{u}) (tf : TriangleFree G)
    (ce : NoCheapHalf G w (23/1000)) (h : Split w I D t) (ht : 0 ≤ t) :
    2*(23/1000)*(1+t)^2/(1-loss t) ≤ density G D ∧
    t^2*heavyFee t ≤ heavyGap G D t ∧
    t^2*lightFee t ≤ lightGap G w I t ∧
    t*(heavyGap G D t - (21/250)*t^2)/(1+t) ≤ lightGap G w I t - (117/2000)*t^2 ∧
    (59/200 ≤ density G w → 37/500*t^2 ≤ lightGap G w I t) :=
  profiles (selected bcl tf) tf ce h ht

theorem Reserve.Scope.quota_partitions (s : Reserve.Scope G w)
    (bcl : Selection.Partitions.{u}) (h : Reserve.Mark G w I D Z U t m B)
    (ht : 0 ≤ t) (f c : ℝ) :
    let v := density G U
    let C := interaction G I U
    let γ : ℝ := 4/27
    0 ≤ (density G D-2*(23/1000)+γ*t^2)*f^2+
      t*(density G D+v+γ*t*m)*c*(B*c-2*f) ∧
    0 ≤ (density G I-2*(23/1000)+(2/5)*t+γ*t^2)*f^2+
      t*((2/5)*B-2*C+γ*t*m)*c*(B*c-2*f) :=
  s.quota_forms h ht (Or.inr ⟨selected bcl s.tf,le_rfl⟩) f c

end
end L128.Curve
#print axioms L128.Curve.selected
#print axioms L128.Curve.profile_partitions
#print axioms L128.Curve.Reserve.Scope.quota_partitions
