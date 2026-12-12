import PetersenStability.Expansion

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem av_edge (f : Hand→ℝ) (g : Hand→Name→Name→ℝ) :
    av f (fun q=>edgeSum (g q))=edgeSum (fun a b=>av f (fun q=>g q a b)) := by
  unfold edgeSum
  rw [av_sum f _ (fun a q=>∑b∈N a,g q a b)]
  exact sum_congr rfl fun a _=>av_sum f _ (fun b q=>g q a b)

theorem av_div (f g : V → ℝ) (c : ℝ) : av f (fun v=>g v/c)=av f g/c := by
  simp only [div_eq_mul_inv,av_scale]

namespace Plan

variable (p : Plan G w)


theorem debts :
    edgeSum (fun a b=>vacancy G (p.team a) (p.team b))=2*p.holes := by
  rw [holes,mul_div_cancel₀ _ (show (2:ℝ)≠0 by norm_num)]
  rw [edge_sum]
  rfl

theorem refund (s : Fin 5) (l : Bool) :
    (1/12-3/200)*p.holes+lambda l*p.missing (away s) ≤
      av (p.fees s l) (fun q=>p.missing (inside q)) := by
  have E : edgeSum (fun a b=>(1/12-3/200)*vacancy G (p.team a) (p.team b)+
      lambda l*(bothIn (away s) a b*vacancy G (p.team a) (p.team b))) ≤
       edgeSum (fun a b=>av (p.fees s l) (fun q=>bothIn (inside q) a b*vacancy G (p.team a) (p.team b))) := by
    refine edge_le fun a b ha=>?_
    rw [av_scale]
    linarith only [mul_le_mul_of_nonneg_right (p.edge_floor s l a b ha)
      (vacancy_nn G (p.team_nn a) (p.team_nn b))]
  rw [edge_add,edge_scale,edge_scale,p.debts] at E
  unfold missing
  rw [av_div,av_edge _ (fun q a b=>bothIn (inside q) a b*vacancy G (p.team a) (p.team b))]
  linarith only [E]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.debts
#print axioms L128.PetersenStability.Plan.refund

