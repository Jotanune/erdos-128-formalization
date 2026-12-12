import Fork.Stock

namespace L128.Bound23.Price.Fork
open Erdos128 Universal Universal.Price Curve.Reserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

structure Context {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (α : ℝ)
    : Prop extends Scope G w where
  hp : 0 < α
  hu : α < 1/2
  cap : ∀ I, Subweight w I → energy G I=0 → (∑ i,I i) < α

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w P I Z U : V → ℝ}
variable {α d : ℝ}

theorem Context.derive (sc : Scope G w) (hp : 0 < α) (hu : α < 1/2)
    (ht : 0 < 2*(23/1000)*(1+(1-2*α))^2-(1-2*α)*density G w) :
    Context G w α := by
  refine ⟨sc,hp,hu,?_⟩
  intro I hI he
  by_contra! h
  let c := α/(∑ i,I i)
  have hc : 0 ≤ c := div_nonneg hp.le (hp.le.trans h)
  have hx : c ≤ 1 := (div_le_one (hp.trans_le h)).mpr h
  have hS : Subweight w (fun i => c*I i) :=
    fun i => ⟨mul_nonneg hc (hI i).1,(mul_le_of_le_one_left (hI i).1 hx).trans (hI i).2⟩
  have hF := (complement sc.hw hS (y:=1-2*α)
    (by unfold c;rw [← Finset.mul_sum,div_mul_cancel₀ α (hp.trans_le h).ne'];ring)).light_basic sc.ce
      (by linarith only [hu])
  rw [energy_scale,he] at hF
  linarith only [hF,ht]

theorem Context.lower (sc : Scope G w) (h : density G w ≤ 59/200) :
    Context G w (191/500) :=
  Context.derive sc (by norm_num) (by norm_num) (by linarith only [h])

theorem Context.upper (sc : Scope G w) : Context G w (79/200) :=
  Context.derive sc (by norm_num) (by norm_num) (by linarith only [sc.hr])

theorem Context.neighborhood (sc : Context G w α) (u : V) :
    weightedDegree G w u < α := by
  apply sc.cap (restricted w (neighborSites G u))
  · intro j
    by_cases h : G.Adj u j <;> simp [restricted,neighborSites,h,sc.hw.1 j]
  · exact energy_restricted_independent G w _ (neighborhood_independent G sc.tf u)

theorem Chosen.heavy (hp : Chosen w P d) (sc : Scope G w) (hd : 0 ≤ d) :
    0 ≤ density G P-46/1000-92/1000*d-46/1000*d^2 := by
  unfold density
  linarith only [proportional sc.ce hp.bought hp.mass (by linarith only [hd])]

theorem Chosen.light (hp : Chosen w P d) (sc : Scope G w) (hd : d ≤ 0) :
    0 ≤ density G P-46/1000-46/1000*d^2-d*(density G w-92/1000) := by
  have h := (complement sc.hw hp.bought (y:= -d) (by linarith only [hp.mass])).light_basic
    sc.ce (neg_nonneg.mpr hd)
  unfold density at h ⊢
  linarith only [h]

theorem Chosen.full (hp : Chosen w P d) (sc : Scope G w) (hd : 0 ≤ d)
    (hz : Subweight P Z) (he : density G Z=0) :
    let U := fun i => P i-Z i
    let m := 1-2*(∑ i,Z i)
    let r := 2*(∑ i,U i)
    0 ≤ r*m*(density G P-46/1000)-46/1000*r*d-m*d*density G U := by
  let I := fun i => w i-P i
  have hs : Split w I P d :=
    ⟨fun i => ⟨sub_nonneg.mpr (hp.bought i).2,sub_le_self _ (hp.bought i).1⟩,
      hp.bought,fun _ => sub_add_cancel _ _, by unfold I;rw [Finset.sum_sub_distrib,sc.hw.2,hp.mass];ring,
      hp.mass⟩
  unfold density at he
  have hM := Curve.Reserve.mark G hs hz (by linarith only [he])
  have ht := (sc.schur hM hd 1 0).1
  dsimp only
  rw [Finset.sum_sub_distrib,hp.mass]
  linarith only [ht]

theorem Chosen.keep (hp : Chosen w P d) (sc : Scope G w) (hd : 0 ≤ d)
    (hz : Subweight P Z) (he : density G Z=0) :
    0 ≤ (1-2*(∑ i,Z i))*(density G P-46/1000)-46/1000*d := by
  unfold density at he
  have hE : energy G Z=0 := by linarith only [he]
  have h := retain sc.ce (by norm_num) hp.bought hz hE rfl hp.mass hd
  have hm : 0 < 1-2*(∑ i,Z i) := by
    linarith only [independent_mass sc.ce (by norm_num) hp.bought hz hE rfl]
  have hx := mul_le_mul_of_nonneg_left h hm.le
  rw [mul_add,← mul_assoc (1-2*(∑ i,Z i)) (_/_) d,mul_div_cancel₀ _ hm.ne'] at hx
  unfold density
  linarith only [hx]

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Context.derive
