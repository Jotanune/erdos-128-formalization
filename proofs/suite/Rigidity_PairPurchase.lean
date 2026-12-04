import Rigidity_AtomicPrices
import Rigidity_KernelPurchase
import Rigidity_PairEquality

open Set MeasureTheory
namespace SparseHalfSuite.Pairs
noncomputable section
variable {J : Type}

/-- An explicit countable purchase attains the dual bill at a strictly positive price. -/
theorem exact_purchase (u v : J → ℝ) (su : Summable u) (un : ∀ i, 0 ≤ u i)
    (vp : ∀ i, 0 < v i) (vc : ∀ i, v i ≤ 1/5) (room : 1/10 < ∑' i,u i) :
    ∃ (t : ℝ) (z : J → ℝ), 0 < t ∧ t ≤ 1/5 ∧ (∀ i, z i ∈ Icc 0 (u i)) ∧
      (∑' i,z i) = (∑' i,u i)-1/10 ∧
      (∑' i,v i*z i) = (∑' i,u i*min t (v i))-t/10 := by
  classical
  let m := (∑' i,u i)-1/10
  have pm : 0 < m := sub_pos.mpr room
  have rm : m ≤ ∑' i,u i := by dsimp [m];linarith
  obtain ⟨t,t0,tc,below,upto⟩ := countable_threshold u v un su vp vc pm rm
  let ν := priceLaw u v
  letI : IsFiniteMeasure ν := finite_prices u v un su
  have low : ν.real (Iio t) ≤ m := (real_price_part u v un su measurableSet_Iio).trans_le below
  have high : m ≤ ν.real (Iic t) := upto.trans_eq (real_price_part u v un su measurableSet_Iic).symm
  obtain ⟨θ,b,paid⟩ := Graphon.buy_mass ν low high
  let z := fun i => u i * Graphon.buyAt t θ (v i)
  have unit i : Graphon.buyAt t θ (v i) ∈ Icc 0 1 := by
    rw [Graphon.buy_values];split_ifs <;> first | exact b | exact ⟨le_rfl,zero_le_one⟩ | exact ⟨zero_le_one,le_rfl⟩
  have bounds i : z i ∈ Icc 0 (u i) :=
    ⟨mul_nonneg (un i) (unit i).1,mul_le_of_le_one_right (un i) (unit i).2⟩
  have zs : Summable z := Summable.of_nonneg_of_le (fun i => (bounds i).1) (fun i => (bounds i).2) su
  have part (S : Set ℝ) : Summable (pricePart u v S) := su.indicator _
  have splitting i : z i = pricePart u v (Iio t) i + θ*pricePart u v {t} i := by
    rcases lt_trichotomy (v i) t with l|e|g
    · simp [z,Graphon.buy_values,pricePart,Set.indicator,l,l.ne]
    · simp [z,Graphon.buy_values,pricePart,Set.indicator,e,mul_comm]
    · simp [z,Graphon.buy_values,pricePart,Set.indicator,not_lt.mpr g.le,g.ne']
  have mass : (∑' i,z i)=m := by
    simp_rw [splitting]
    rw [(part (Iio t)).tsum_add ((part {t}).mul_left θ),tsum_mul_left,
        ← real_price_part u v un su measurableSet_Iio, ← real_price_part u v un su (measurableSet_singleton t)]
    unfold Graphon.buyAt at paid
    rw [integral_add ((integrable_const _).indicator measurableSet_Iio)
        ((integrable_const _).indicator (measurableSet_singleton t)),integral_indicator_const _ measurableSet_Iio,
        integral_indicator_const _ (measurableSet_singleton t)] at paid
    simpa [ν,smul_eq_mul,mul_comm] using paid
  have linear i : v i*z i = u i*min t (v i)-t*(u i-z i) := by
    rcases lt_trichotomy (v i) t with l|e|g
    · simp [z,Graphon.buy_values,l,min_eq_right l.le,mul_comm]
    · simp [z,Graphon.buy_values,e];ring
    · simp [z,Graphon.buy_values,not_lt.mpr g.le,g.ne',min_eq_left g.le,mul_comm]
  have sp : Summable (fun i => u i*min t (v i)) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (un i) (le_min t0.le (vp i).le))
    (fun i => mul_le_mul_of_nonneg_left (min_le_left _ _) (un i)) (su.mul_right t)
  refine ⟨t,z,t0,tc,bounds,mass,?_⟩
  simp_rw [linear]
  rw [sp.tsum_sub ((su.sub zs).mul_left t),tsum_mul_left,su.tsum_sub zs,mass]
  dsimp [m];ring

end
end SparseHalfSuite.Pairs
#print axioms SparseHalfSuite.Pairs.exact_purchase

