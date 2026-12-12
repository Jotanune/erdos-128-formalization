import PetersenCurve.LargeLabels

/- Incidence on the ten classes, including nonadjacency. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i z u : V}

def antipode (s : Place) : Place := (s.1,Sum.swap s.2)
theorem reverse_pole (M : Frame G X Y) (s : Place) :
    (M.pole (antipode s)).b=(M.pole s).a := by
  rcases s with ⟨j,b|b⟩ <;> rfl

theorem twin (s t : Place) : antipode s=t ↔ Examples.paired 1 s t := by
  rcases s with ⟨j,b|b⟩ <;> rcases t with ⟨k,c|c⟩ <;>
    rw [Subsingleton.elim b (0 : Fin 1),Subsingleton.elim c (0 : Fin 1)] <;>
    simp [antipode,Examples.paired,Examples.joined,Examples.shift]

omit [Fintype V] in
theorem hit_iff (G : SimpleGraph V) (x y : V) : G.Adj x y ↔ bit G x y=1 := by
  by_cases e : G.Adj x y <;> norm_num [bit,e]

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem cross_id (M : Frame G X Y) (hc : M.clean) (hi : 0<X i) (s : Place) :
    G.Adj (M.pole s).a i ↔ Examples.sees (M.code i) s.1 s.2 := by
  rcases s with ⟨j,b|b⟩
  · exact p.decoded M hc hi j
  · change G.Adj (M.axis j).b i ↔ ¬Examples.bit (M.code i) j
    rw [←p.decoded M hc hi j]
    have he := p.pole_sum (M.axis j) hi
    unfold hit at he
    split_ifs at he <;> norm_num at * <;> tauto

theorem small_large (M : Frame G X Y) (hc : M.clean) (hi : 0<X i) (hz : 0<Y z) :
    G.Adj i z ↔ petersen.Adj (.inl (M.code i)) (.inr (M.site z)) := by
  refine Iff.trans ?_ (p.cross_id M hc hi (M.site z))
  rw [G.adj_comm _ i,hit_iff,hit_iff G i (M.pole (M.site z)).a,p.col_id M hz i hi]

theorem large_large (M : Frame G X Y) (hz : 0<Y z) (hu : 0<Y u) :
    G.Adj z u ↔ petersen.Adj (.inr (M.site z)) (.inr (M.site u)) := by
  refine Iff.trans ?_ (twin (M.site z) (M.site u))
  rw [eq_comm,p.named M hu,reverse_pole,p.linked hz hu,p.linked (M.pole (M.site z)).pos hu]
  unfold OppCol
  exact forall_congr' (fun i => forall_congr' (fun hi => by rw [p.col_id M hz i hi]))

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.small_large
#print axioms L128.PetersenCurve.Tight.large_large

