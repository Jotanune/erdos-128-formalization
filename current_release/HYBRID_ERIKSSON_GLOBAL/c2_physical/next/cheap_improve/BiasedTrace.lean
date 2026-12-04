import BiasedRoot
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

def edgeD (q:Law I) (a J:I→I→ℝ) := E2 q (fun v z=>degrees q a v*a v z*(1+J v z))

theorem exact_path_charge (q:Law I) (a J:I→I→ℝ) (sy:∀ v z,a v z=a z v)
    (js:∀ v z,J v z=J z v) (an:∀ v z,0≤a v z)
    (parity:∀ v t z,1-J v z≤(1+J v t)+(1+J t z)) :
    E2 q (fun v z=>paths q a v z*(1-J v z)) ≤ 2*edgeD q a J := by
  let d:=degrees q a
  let e v z:=a v z*(1+J v z)
  have es v z:e v z=e z v := by dsimp [e];rw [sy v z,js v z]
  have budget (v z:I): paths q a v z*(1-J v z)≤q.E (fun t=>e v t*a t z+a v t*e t z) := by
    rw [←q.scaleR];apply q.mono;intro t
    have H:=mul_le_mul_of_nonneg_left (parity v t z) (mul_nonneg (an v t) (an t z))
    dsimp [e];nlinarith only [H]
  have swap (v:I):q.E (fun z=>q.E (fun t=>e v t*a t z+a v t*e t z))=
      q.E (fun t=>e v t*d t+a v t*q.E (e t)) := by
    rw [q.double_swap (fun z t=>e v t*a t z+a v t*e t z)]
    apply q.cong;intro t
    rw [q.add,q.scale,q.scale]
  have one: E2 q (fun v t=>e v t*d t)=edgeD q a J := by
    rw [E2_swap];apply eq2;intro v t;rw [es t v];dsimp [e,d];ring
  have two: E2 q (fun v t=>a v t*q.E (e t))=edgeD q a J := by
    rw [(weighted_end q a sy _).1]
    unfold edgeD E2
    apply q.cong;intro v
    rw [←q.scale];apply q.cong;intro t;dsimp [e];ring
  have h:=lift2 q budget
  have total : E2 q (fun v z=>q.E (fun t=>e v t*a t z+a v t*e t z))=
      E2 q (fun v t=>e v t*d t)+E2 q (fun v t=>a v t*q.E (e t)) := by
    rw [←E2_add]
    exact q.cong swap
  rw [total,one,two] at h;linarith only [h]

set_option maxHeartbeats 450000 in
theorem biased_trace (q:Law I) (a J:I→I→ℝ) (sy:∀ v z,a v z=a z v)
    (js:∀ v z,J v z=J z v) (bit:∀ v z,a v z=0 ∨ a v z=1)
    (tr:∀ v t z,a v t*a t z*a v z=0)
    (parity:∀ v t z,1-J v z≤(1+J v t)+(1+J t z)) :
    2*q.E (fun v=>(degrees q a v)^2)-6*edgeD q a J ≤
      E2 q (fun v z=>degrees q a v*J v z^2) := by
  let d:=degrees q a
  let P:=paths q a
  have an v z:0≤a v z := by rcases bit v z with h|h <;> simp [h]
  have am v z:a v z≤1 := by rcases bit v z with h|h <;> simp [h]
  have dn (v:I):0≤d v := q.nonneg (an v)
  have pn v z:0≤P v z := q.nonneg fun t=>mul_nonneg (an v t) (an t z)
  have cap v z:P v z≤d v := q.mono fun t=>mul_le_of_le_one_right (an v t) (am t z)
  have dis v z (h:a v z=1):P v z=0 := by
    have f t:a v t*a t z=0 := by simpa [h] using tr v t z
    exact (q.cong f).trans (q.const 0)
  have sumcap v z:d v*a v z+P v z≤d v := by
    rcases bit v z with h|h
    · simpa only [h,mul_zero,zero_add] using cap v z
    · rw [h,dis v z h,mul_one,add_zero]
  have local_bound (v z:I):
      d v*a v z+P v z-2*(d v*a v z*(1+J v z))-2*(P v z*(1-J v z)) ≤ d v*J v z^2 := by
    have h1:=mul_le_mul_of_nonneg_left (signed_square_lower (J v z)).1 (mul_nonneg (dn v) (an v z))
    have h2:=mul_le_mul_of_nonneg_left (signed_square_lower (J v z)).2 (pn v z)
    have h3:=mul_le_mul_of_nonneg_right (sumcap v z) (sq_nonneg (J v z))
    nlinarith only [h1,h2,h3]
  have h:=lift2 q local_bound
  have da: E2 q (fun v z=>d v*a v z)=q.E (fun v=>d v^2) := by
    unfold E2;apply q.cong;intro v;rw [q.scale];change d v*d v=d v^2;ring
  have bill:=exact_path_charge q a J sy js an parity
  have hp : E2 q P=q.E (fun v=>d v^2):=path_total q a sy
  simp only [E2_sub,E2_add,E2_scale,da,hp] at h
  change q.E (fun v=>d v^2)+q.E (fun v=>d v^2)-2*edgeD q a J-2*E2 q (fun v z=>P v z*(1-J v z))≤_ at h
  linarith only [h,bill]

end CheapDiscount
#print axioms CheapDiscount.biased_trace





