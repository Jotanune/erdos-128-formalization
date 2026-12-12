import PetersenCurve.Base

/- Support lines for the two prices in each of the three opposite
    pairs of classes. The argument includes fractional occupancies. -/
namespace L128.PetersenCurve
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {L m z a b u v E p n c q : ℝ}

structure Bill (L z p n c : ℝ) : Prop where
  low : 0 ≤ n
  high : n ≤ 2*L
  first : p*n ≤ c
  second : L*p+(1+z-p)*(n-L) ≤ c

theorem bill (ha : 0≤a) (hb : 0≤b) (ha' : a≤L) (hb' : b≤L)
    (hz : z=u+v) (hE : 0 ≤ E) (he : a+b-L ≤ E) :
    Bill L z (min u v) (a+b) (u*a+v*b+E) := by
  refine ⟨add_nonneg ha hb,by linarith,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left u v) ha,
      mul_le_mul_of_nonneg_right (min_le_right u v) hb,hE]
  · rw [hz]
    rcases le_total u v with h|h
    · rw [min_eq_left h]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha'),he]
    · rw [min_eq_right h]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb'),he]

theorem Bill.support (h : Bill L z p n c) (hl : p≤q) (hu : q≤1+z-p) :
    L*p+q*(n-L) ≤ c := by
  rcases le_total n L with h'|h'
  · linarith only [h.first,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h')]
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h'))).trans h.second

theorem Bill.excess (h : Bill L z p n c) (hp : 0≤p) : (1+z)*(n-L) ≤ c := by
  linarith only [h.second,mul_nonneg hp (sub_nonneg.mpr h.high)]

structure Prices (m z : ℝ) (p : Fin 3 → ℝ) : Prop where
  pos : ∀ i,0≤p i
  mid : ∀ i,2*p i≤z
  avoid : ∀ i,z-m≤p i
  pairs : ∀ i,z-m/2 ≤ (∑ j,p j)-p i
  left : z≤m → 2*z-m ≤ ∑ j,p j
  right : m≤z → z ≤ ∑ j,p j

variable {P A C : Fin 3 → ℝ}

theorem order_bound (hm : m=3*L-1) (hL : 1≤L) (hz : 0≤z) (hu : z≤2*m)
    (hn : ∑ i,A i=2*m+1-z)
    (hp : Prices m z P) (h : ∀ i,Bill L z (P i) (A i) (C i)) :
    m ≤ ∑ i,C i := by
  have hh : 2≤m := by linarith
  by_cases left : z ≤ m-1
  · have h₀ := sum_le_sum (s:=univ) (fun i _ => (h i).excess (hp.pos i))
    rw [←mul_sum,sum_sub_distrib,hn] at h₀
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₀
    rw [hm] at h₀ ⊢
    rw [hm] at left
    linarith only [h₀,mul_nonneg hz (sub_nonneg.mpr left)]
  by_cases right : m+1≤z
  · have h₀ := sum_le_sum (s:=univ) (fun i _ =>
      (mul_le_mul_of_nonneg_right (hp.avoid i) (h i).low).trans (h i).first)
    rw [←mul_sum,hn] at h₀
    linarith only [h₀,mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr hu)]
  obtain ⟨i,-,hi⟩ := exists_max_image (univ : Finset (Fin 3)) P ⟨0,mem_univ _⟩
  have hx (j:Fin 3) : P j ≤ P i := hi j (mem_univ j)
  have pay {k : ℝ} (hl : ∀ j,P j ≤ k) (hv : ∀ j,k≤1+z-P j) :
      L*(∑ j,P j) + k*(m-z) ≤ ∑ j,C j := by
    have H := sum_le_sum (s:=univ) (fun j _ => (h j).support (hl j) (hv j))
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,hn] at H
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
    rwa [show 2*m+1-z-3*L=m-z by linarith] at H
  rcases le_total m z with H|H
  · have J := pay hx (fun j=>by linarith only [hp.mid i,hp.mid j])
    have low := mul_le_mul_of_nonneg_left (hp.right H) (show 0≤L-(z-m) by linarith)
    have pair := mul_le_mul_of_nonneg_left (hp.pairs i) (sub_nonneg.mpr H)
    have rem := mul_nonneg (sub_nonneg.mpr hL) (show 0≤m-(z-m)/2 by linarith)
    rw [hm] at J low pair rem ⊢
    linarith only [J,low,pair,rem]
  · have J := pay (k:=1+z-P i) (fun j=>by linarith only [hp.mid i,hp.mid j])
      (fun j=>by linarith only [hx j])
    have low := mul_le_mul_of_nonneg_left (hp.left H) (show 0≤L-(m-z) by linarith)
    have pair := mul_le_mul_of_nonneg_left (hp.pairs i) (sub_nonneg.mpr H)
    have rem := mul_nonneg (sub_nonneg.mpr hL) (show 0≤m-(m-z)/2 by linarith)
    rw [hm] at J low pair rem ⊢
    linarith only [J,low,pair,rem]

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.order_bound

