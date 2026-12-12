import Fork.Buy

namespace L128.Bound23.Price.Fork.Buy
open Erdos128 Host Universal
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {r : ℕ → V}
variable {b : Buy}

structure Scales (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (b : Buy) (z : Pole) : Prop where
  m0 : moment G w r b.ones = b.k
  m1 : moment G w r b.diffD = b.k*z.d
  m2 : moment G w r b.q = b.k*z.q
  m3 : moment G w r b.marked = b.k*z.a
  c0 : density G (localWeight G w r b.p) = (b.k:ℝ)^2*z.p
  c1 : density G (localWeight G w r b.comp) = (b.k:ℝ)^2*z.i
  c2 : density G (localWeight G w r b.ones) = (b.k:ℝ)^2*z.ρ
  c3 : density G (localWeight G w r b.unmarked) = (b.k:ℝ)^2*z.v

theorem density_mul {f F : V → ℝ} (G : SimpleGraph V) {k : ℝ} (h : f=fun i => k*F i) :
    density G f=k^2*density G F := by
  rw [h,density,density,energy_scale]
  ring

theorem scaling (hb : b.test=true) (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V) :
    Scales G w r b (b.pole G w r) := by
  let k := (b.k:ℝ)
  let D := b.mass G w r
  let Z := restricted D (neighborSites G (r b.j))
  have hk : k ≠ 0 := (positive hb).ne'
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hb
  have hh (i : V) : visible G r b.ones i=k := by
    rw [visible,ones,at_pack _ (mask_lt G r i)]
  have he (i : V) : w i*visible G r b.p i=k*D i :=
    (mul_div_cancel₀ _ hk).symm
  have hD : localWeight G w r b.p = fun i => k*D i := funext he
  have hZ : localWeight G w r b.marked = fun i => k*Z i := by
    funext i
    change w i*visible G r b.marked i=k*Z i
    rw [visible,marked,at_pack _ (mask_lt G r i)]
    by_cases h : G.Adj (r b.j) i <;>
      simp only [Z,restricted,neighborSites,Set.mem_setOf_eq,mask_bit G r i hb.1.2,h,if_true,
        if_false,Int.cast_zero,mul_zero]
    exact he i
  have hI : localWeight G w r b.comp = fun i => k*(w i-D i) := by
    funext i
    change w i*visible G r b.comp i=k*(w i-D i)
    rw [visible,comp,at_pack _ (mask_lt G r i),Int.cast_sub]
    change w i*(k-visible G r b.p i)=_
    linarith only [he i]
  have hW : localWeight G w r b.ones=fun i => k*w i := by
    funext i
    change w i*visible G r b.ones i=_
    rw [hh,mul_comm]
  have hU : localWeight G w r b.unmarked=fun i => k*(D i-Z i) := by
    funext i
    rw [mul_sub,← congrFun hD i,← congrFun hZ i]
    change w i*visible G r b.unmarked i=w i*visible G r b.p i-w i*visible G r b.marked i
    rw [visible,unmarked,diff,at_pack _ (mask_lt G r i),Int.cast_sub,mul_sub]
    rfl
  refine ⟨?_,?_,?_,?_,density_mul G hD,density_mul G hI,density_mul G hW,density_mul G hU⟩
  · simp only [moment,lawMean,hh,← Finset.sum_mul,hw.2,one_mul,k]
  · have hx (i) : w i*visible G r b.diffD i = 2*(k*D i)-k*w i := by
      rw [visible,diffD,at_pack _ (mask_lt G r i),Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
      change w i*(2*visible G r b.p i-k)=_
      linarith only [he i]
    change lawMean w _=k*(2*(∑ i,D i)-1)
    rw [lawMean]
    simp only [hx,Finset.sum_sub_distrib,← Finset.mul_sum,hw.2]
    ring
  · exact (mul_div_cancel₀ _ hk).symm
  · change (∑ i, localWeight G w r b.marked i)=k*(∑ i,Z i)
    rw [hZ,Finset.mul_sum]

end
end L128.Bound23.Price.Fork.Buy
#print axioms L128.Bound23.Price.Fork.Buy.scaling
