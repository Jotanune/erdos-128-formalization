import ThirdVegaTriples
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}


namespace Weighted
variable {w : V (Site n)} (h : Weighted w)
include h

theorem triple (l : Fin (n+1)) (b : Fin (n+2)) (v : Core n)
    (count : ∀ i,edgeSum n l b i=1+if i=v then 1 else 0) :
    centre w≤core w v := by
  have rp:=h.red_pos l.succ (by simp)
  have a:=h.setup.core _ rp
  have c:=h.setup.core _ (h.blue_pos b)
  have d:=h.setup.core _ (h.green_pos l)
  have allm:=h.setup.total
  have count' : row (base n) (core w) (red l.succ)+row (base n) (core w) (blue b)+
      row (base n) (core w) (green l)=(∑ i,core w i)+core w v := by
    unfold row
    rw [←sum_add_distrib,←sum_add_distrib]
    simp_rw [←add_mul]
    change (∑ i,edgeSum n l b i*core w i)=_
    simp [count,add_mul,sum_add_distrib,ite_mul]
  simp only [side,Fin.sum_univ_three] at allm
  change 1/3≤_+left w 0+right w 0 at a
  change 1/3≤_+left w 1+right w 1 at c
  change 1/3≤_+left w 2+right w 2 at d
  unfold centre
  linarith only [a,c,d,allm,count']

theorem two (v l : Core n) (i : Fin 3) (vi : zone v=i) (li : zone l=i) (off : v≠l) :
    core w v+core w l≤border w i := by
  let f (z : Core n):=if zone z=i then core w z else 0
  have pos (z) : 0≤f z:=by unfold f;split;exact h.setup.unc _;exact le_rfl
  have step:=sum_le_sum_of_subset_of_nonneg (subset_univ ({v,l}:Finset (Core n)))
    (f:=f) (fun z _ _=>pos z)
  rw [sum_insert (by simp [off]),sum_singleton] at step
  simpa only [f,vi,li,if_true] using step

theorem high_index (hm : 1≤n) (bmrs : OrdinaryAndrasfai) :
    beta (graph n) w<1/50 := by
  rcases le_or_gt (centre w) (1/18) with little|big
  · exact h.small bmrs little
  let a : Fin (n+1):=0
  let b : Fin (n+1):=⟨1,by omega⟩
  have va : a.succ.val=1:=rfl
  have vb : b.succ.val=2:=rfl
  have rab : red a.succ ≠ red b.succ := by
    simp only [red,ne_eq,Sum.inl.injEq]
    omega
  have gab : green a ≠ green b := by
    simp only [green,ne_eq,Sum.inr.injEq]
    have ha : a.val=0:=rfl
    have hb : b.val=1:=rfl
    omega
  have r1:=h.triple a _ _ (count_red a)
  have r2:=h.triple b _ _ (count_red b)
  have g0:=h.triple a _ _ (count_green a)
  have g1:=h.triple b _ _ (count_green b)
  have r : 2*centre w≤border w 0:=by
    linarith only [r1,r2,h.two _ _ 0 rfl rfl rab]
  have g : 2*centre w≤border w 2:=by
    linarith only [g0,g1,h.two _ _ 2 rfl rfl gab]
  have miss:=h.miss_pair (green b) (red a.succ) (blue b.succ) (h.green_pos b)
    (by simp [red,blue]) (by simp [zone,red,green]) (by simp [zone,blue,green])
    (by rw [gr,if_neg];exact Nat.lt_irrefl 1)
    (by rw [symmetry n,bg,if_neg];exact (by decide : ¬2≤(1:ℕ)))
  change core w (red a.succ)+core w (blue b.succ)+price w 2 ≤ border w 2 at miss
  apply h.red_finish (by linarith only [big,r])
  linarith only [h.border_total,h.blue_large,r,g,h.price_total,h.price_nonneg 0,
    h.price_nonneg 1,miss,h.blue_pos b.succ,r1]
end Weighted

end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.triple
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.two
#print axioms SparseHalfSuite.Graphon.Third.Crown.Weighted.high_index
