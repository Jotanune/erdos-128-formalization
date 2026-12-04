import RootMean
open CheapCutTwoRoots.Law
namespace CheapCutTwoRoots
variable {I : Type} [Fintype I]

def E2 (q : Law I) (f : I→I→ℝ) := q.E (fun v=>q.E (f v))
theorem lift2 (q : Law I) {f g : I→I→ℝ} (h:∀ v z,f v z≤g v z) : E2 q f≤E2 q g := q.mono fun v=>q.mono (h v)
theorem eq2 (q : Law I) {f g : I→I→ℝ} (h:∀ v z,f v z=g v z) : E2 q f=E2 q g := q.cong fun v=>q.cong (h v)
theorem E2_add (q:Law I) (f g : I→I→ℝ) : E2 q (fun v z=>f v z+g v z)=E2 q f+E2 q g := by simp only [E2,Law.add]
theorem E2_sub (q:Law I) (f g : I→I→ℝ) : E2 q (fun v z=>f v z-g v z)=E2 q f-E2 q g := by simp only [E2,Law.sub]
theorem E2_scale (q:Law I) (c:ℝ) (f : I→I→ℝ) : E2 q (fun v z=>c*f v z)=c*E2 q f := by simp only [E2,Law.scale]
theorem E2_swap (q:Law I) (f : I→I→ℝ) : E2 q f=E2 q (fun z v=>f v z) := q.double_swap f

abbrev paths (q:Law I) (a:I→I→ℝ) (v z:I) := q.E (fun t=>a v t*a t z)
abbrev degrees (q:Law I) (a:I→I→ℝ) (v:I) := q.E (a v)

theorem path_total (q:Law I) (a:I→I→ℝ) (sym:∀ v z,a v z=a z v) :
    E2 q (paths q a)=q.E (fun v=>(degrees q a v)^2) := by
  let d:=degrees q a
  change q.E (fun v=>q.E (fun z=>q.E (fun t=>a v t*a t z)))=_
  have step (v:I) : q.E (fun z=>q.E (fun t=>a v t*a t z))=q.E (fun t=>a t v*d t) := by
    rw [q.double_swap (fun z t=>a v t*a t z)]
    apply q.cong;intro t
    rw [q.scale,sym v t]
  simp only [step]
  rw [q.double_swap (fun v t=>a t v*d t)]
  apply q.cong;intro t
  rw [q.scaleR]
  change d t*d t=d t^2
  ring

theorem path_charge (q:Law I) (a J : I→I→ℝ)
    (a0:∀ v z,0≤a v z) (a1:∀ v z,a v z≤1) (jp:∀ v z,0≤1+J v z)
    (parity:∀ v t z,1-J v z≤(1+J v t)+(1+J t z)) :
    E2 q (fun v z=>paths q a v z*(1-J v z)) ≤ 2*E2 q (fun v z=>a v z*(1+J v z)) := by
  let e v z:=a v z*(1+J v z)
  have cheapest (v z:I) : paths q a v z*(1-J v z)≤q.E (fun t=>e v t+e t z) := by
    rw [←q.scaleR]; apply q.mono;intro t
    have pay:=mul_le_mul_of_nonneg_left (parity v t z) (mul_nonneg (a0 v t) (a0 t z))
    have l:=mul_le_mul_of_nonneg_left (a1 t z) (mul_nonneg (a0 v t) (jp v t))
    have r:=mul_le_mul_of_nonneg_left (a1 v t) (mul_nonneg (a0 t z) (jp t z))
    dsimp [e];nlinarith only [pay,l,r]
  have point:=lift2 q cheapest
  have bil (v z:I) : q.E (fun t=>e v t+e t z)=q.E (e v)+q.E (fun t=>e t z) := q.add _ _
  have finish:E2 q (fun v z=>q.E (fun t=>e v t+e t z))=2*E2 q e := by
    simp only [E2,bil,Law.add,Law.const]
    rw [←q.double_swap e]
    ring
  exact point.trans_eq finish

theorem trace_bound (q:Law I) (a J : I→I→ℝ) (sym:∀ v z,a v z=a z v)
    (bit:∀ v z,a v z=0 ∨ a v z=1)
    (tr:∀ v t z, a v t*a t z*a v z=0)
    (jbound:∀ v z, |J v z|≤1)
    (parity:∀ v t z,1-J v z≤(1+J v t)+(1+J t z)) {D r ε:ℝ} (rp:0<r)
    (mass:E2 q a=r) (bill:E2 q (fun v z=>a v z*(1+J v z))=2*D)
    (dev:q.E (fun v=>|degrees q a v-r|)≤ε) :
    2*r-4*D-(8*D+ε)/r ≤ E2 q (fun v z=>J v z^2) := by
  have a0 v z : 0≤a v z := by rcases bit v z with h|h <;> simp [h]
  have a1 v z : a v z≤1 := by rcases bit v z with h|h <;> simp [h]
  have j0 v z : 0≤1+J v z := by have down:=(_root_.abs_le.mp (jbound v z)).1;linarith
  have square v z : J v z^2≤1 := by have k:=_root_.abs_le.mp (jbound v z);nlinarith only [mul_nonneg (by linarith only [k.1] : 0≤1+J v z) (by linarith only [k.2]:0≤1-J v z)]
  let d := degrees q a
  let path := paths q a
  have p0 v z : 0≤path v z := q.nonneg fun t=>mul_nonneg (a0 v t) (a0 t z)
  have pcap v z : path v z≤d v := q.mono fun t=>mul_le_of_le_one_right (a0 v t) (a1 t z)
  have zeroP v z (h:a v z=1) : path v z=0 := by
    have zero t:a v t*a t z=0 := by simpa [h] using tr v t z
    exact (q.cong zero).trans (q.const 0)
  have charge:=path_charge q a J a0 a1 j0 parity
  rw [bill] at charge
  have r2:r^2≤E2 q path := by
    rw [←mass,path_total q a sym]
    exact q.sq_mean d
  let w (a':I→I→ℝ):=E2 q (fun v z=>a' v z*J v z^2)
  have residual (b:I→I→ℝ) (bn:∀ v z,0≤b v z) (h:I→I→ℝ) (hl:∀ v z,1-2*h v z≤J v z^2) :
      E2 q b-2*E2 q (fun v z=>b v z*h v z)≤w b := by
    rw [←E2_scale,←E2_sub]
    apply lift2;intro v z
    nlinarith only [mul_le_mul_of_nonneg_left (hl v z) (bn v z)]
  have first:=residual a a0 (fun v z=>1+J v z) (fun v z=>(signed_square_lower _).1)
  have second:=residual path p0 (fun v z=>1-J v z) (fun v z=>(signed_square_lower _).2)
  rw [mass,bill] at first
  apply weighted_traces rp (one:=w a) (two:=w path) (excess:=q.E (fun v=>|d v-r|)) (by linarith only [first]) (by linarith only [second,r2,charge]) _ dev
  have local_bound (v z:I) : (a v z+ (1/r)*path v z)*J v z^2 ≤ J v z^2 + (1/r)*|d v-r| := by
    have exc:0≤(1/r)*|d v-r| := mul_nonneg (by positivity) (abs_nonneg _)
    rcases bit v z with h|h
    · have hprice : (1/r)*path v z ≤ 1+(1/r)*|d v-r| := by
        apply le_of_mul_le_mul_left (a:=r) _ rp
        have ri:r*(1/r)=1 := by field_simp
        have diff:=le_abs_self (d v-r)
        nlinarith only [pcap v z,diff,congrArg (fun u:ℝ=>u*path v z) ri,congrArg (fun u:ℝ=>u*|d v-r|) ri]
      rw [h,zero_add]
      have hcap:=mul_le_mul_of_nonneg_right hprice (sq_nonneg (J v z))
      nlinarith only [hcap,mul_le_mul_of_nonneg_left (square v z) exc]
    · simpa only [h,zeroP v z h,mul_zero,add_zero,one_mul,le_add_iff_nonneg_right] using exc
  have dom:=lift2 q local_bound
  have split (v z:I) : (a v z+(1/r)*path v z)*J v z^2=a v z*J v z^2+(1/r)*(path v z*J v z^2) := by ring
  simp only [split,E2_add,E2_scale] at dom
  have del:E2 q (fun v _=>|d v-r|)=q.E (fun v=>|d v-r|) := by simp only [E2,Law.const]
  rw [del] at dom
  change w a+(1/r)*w path ≤ _+(1/r)*_ at dom
  simpa only [one_div,div_eq_inv_mul,mul_one] using dom
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.trace_bound


