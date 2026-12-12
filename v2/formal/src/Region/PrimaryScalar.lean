import Region.PrimaryCert

/-! Reduction from the two actual halves and the two cut comparisons.
All estimates apply to the same maximum cut. -/
namespace L128.Primary
open R609
noncomputable section
set_option maxHeartbeats 900000

def u₀ (y r : ℝ) := 2/25*y^2-(y-1/2)*r

structure Profile (y r j u C h : ℝ) : Prop where
  orient : 1/2 ≤ y
  total : r = 2*(u+C+j)
  large : 2/25*y^2 ≤ j
  mixed : 1/50 < u+d y*C+(d y)^2*j
  cross : 2*j ≤ C
  small : 0 ≤ u
  price : 0 ≤ y/2-5*j
  xx : 3*(y-2/5)*C+6*(y-10*j)*u ≤ h

def Budget (y j u C h D : ℝ) : Prop :=
  (y-D)/2*C + y*u + 4*(4/25*y)*j - (4/25*y)^2*y ≤ h/3

variable {y r j u C h D : ℝ}

theorem Profile.other (p : Profile y r j u C h) : u₀ y r < u := by
  have hy : 0 < y := by linarith only [p.orient]
  have hd : 0 ≤ d y := div_nonneg (sub_nonneg.mpr p.orient) hy.le
  have hh := mul_lt_mul_of_pos_left p.mixed hy
  have he := d_id hy
  have hu : y/25-(y-1/2)*r+d y*j < u := by
    linarith only [hh,congrArg (fun z : ℝ => z*(C+d y*j+j)) he,
      congrArg (fun z : ℝ => (y-1/2)*z) p.total]
  unfold u₀
  linarith only [hu,mul_le_mul_of_nonneg_left p.large hd,congrArg (fun z : ℝ => z*y) he]

theorem Profile.first (p : Profile y r j u C h) (hd : 0 ≤ D) (b : Budget y j u C h D) :
    3*A y r D ≤ h := by
  have hc : 0 ≤ y+D := by linarith only [hd,p.orient]
  have hj : 0 ≤ 7/50*y+D/2 := by linarith only [hd,p.orient]
  have hu := mul_le_mul_of_nonneg_left p.other.le hc
  unfold Budget at b
  unfold u₀ at hu
  unfold A
  linarith only [hu,b,mul_le_mul_of_nonneg_left p.large hj,
    congrArg (fun z : ℝ => (y-D)*z) p.total]

theorem coeff (hy : 1/2 ≤ y) (hu : y ≤ 2/3) (hr : 1/5 ≤ r) (hd : 9/25 ≤ D) :
    0 ≤ 2/5 + D - 18/25*y - 20*u₀ y r := by
  unfold u₀
  linarith only [hy,hd,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)]

theorem Profile.second (p : Profile y r j u C h) (hy : y ≤ 2/3)
    (hr : 1/5 ≤ r) (hd : 9/25 ≤ D) (b : Budget y j u C h D) :
    P y r D ≤ h := by
  have hc : 0 ≤ 2*y+2/5+D-20*j := by linarith only [p.price,hd]
  have hj := mul_le_mul_of_nonneg_left p.large (coeff p.orient hy hr hd)
  have hu := mul_le_mul_of_nonneg_left p.other.le hc
  unfold Budget at b
  unfold u₀ at hu hj
  unfold P
  linarith only [hu,hj,b,p.xx,congrArg (fun z : ℝ => (2*y-2/5-D)*z) p.total]

theorem Profile.far (p : Profile y r j u C h) (hy : 2/3 ≤ y) :
    1377/25000 < h := by
  have hc : 16/225 ≤ C := by nlinarith only [p.large,p.cross,hy]
  have hb : 0 ≤ 6*(y-10*j) := by linarith only [p.price]
  linarith only [p.xx,mul_nonneg hb p.small,hc,
    mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ C by linarith)]

theorem mono {a : ℝ} (hy : 1/2 ≤ y) (hu : y ≤ 2/3) (hr : a ≤ r) :
    P y a (2/5) ≤ P y r (2/5) := by
  have ht := mul_le_mul (show y-1/2 ≤ 1/6 by linarith)
    (show 1-4/5*y ≤ 3/5 by linarith) (by linarith) (by norm_num)
  have hp : 0 ≤ y*(3/5-2/5) - 2*y*(y-1/2)*(1-4/5*y) := by
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ y by linarith)]
  unfold P
  linarith only [mul_le_mul_of_nonneg_left hr hp]

theorem interpolate {a b k : ℝ} (hy : 0 ≤ y) (hl : a ≤ r) (hr : r ≤ b)
    (hab : a < b) (ha : k < P y a (32/125+a/2)) (hb : k < P y b (32/125+b/2)) :
    k < P y r (32/125+r/2) := by
  have hh : 0 < (b-r)*(P y a (32/125+a/2)-k) + (r-a)*(P y b (32/125+b/2)-k) := by
    rcases lt_or_eq_of_le hl with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) (sub_pos.mpr ha).le)
        (mul_pos (sub_pos.mpr h) (sub_pos.mpr hb))
    · subst r
      simpa using mul_pos (sub_pos.mpr hab) (sub_pos.mpr ha)
  have hk := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) hy)
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hab.le)
  unfold P at hh ⊢
  linarith only [hh,hk]

theorem Profile.general (p : Profile y r j u C h) (hr : 7/40 ≤ r)
    (b₁ : r ≤ 1/5 → Budget y j u C h (8/25)) (b₂ : Budget y j u C h (2/5)) :
    201/4000 < h := by
  rcases le_total y (2/3) with hy|hy
  · rcases le_total r (1/5) with ha|ha
    · have h₁ := p.first (by norm_num) (b₁ ha)
      have h₂ := low p.orient hy
      have hp : 0 ≤ y*(1-y-8/25) := mul_nonneg (by linarith only [p.orient]) (by linarith)
      unfold A at h₁ h₂
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hr hp]
    · exact (middle p.orient hy).trans_le ((mono p.orient hy ha).trans
        (p.second hy ha (by norm_num) b₂))
  · linarith only [p.far hy]

theorem Profile.upper (p : Profile y r j u C h) (hr : 1243/5000 ≤ r)
    (b₂ : Budget y j u C h (2/5)) (b₃ : Budget y j u C h (32/125+r/2)) :
    1377/25000 < h := by
  rcases le_total y (2/3) with hy|hy
  · have hh : 1/5 ≤ r := by linarith
    rcases le_total r (36/125) with ha|ha
    · refine lt_of_lt_of_le ?_ (p.second hy hh (by linarith) b₃)
      apply interpolate (by linarith only [p.orient]) hr ha (by norm_num)
      · rw [show (32/125:ℝ)+(1243/5000)/2 = 3803/10000 by norm_num]
        exact high p.orient hy
      · rw [show (32/125:ℝ)+(36/125)/2 = 2/5 by norm_num]
        exact last p.orient hy
    · exact (last p.orient hy).trans_le ((mono p.orient hy ha).trans
        (p.second hy hh (by norm_num) b₂))
  · exact p.far hy

theorem Profile.paid (p : Profile y r j u C h) (hr : r ≤ 1/2) (ha : 201/4000 < h)
    (hb : 1243/5000 ≤ r → 1377/25000 < h) :
    4973/100000 + (C-2*j)/125 < h := by
  have hj : 1/50 ≤ j := by nlinarith only [p.orient,p.large]
  rcases le_total r (1243/5000) with ht|ht
  · linarith only [p.small,p.total,ht,hj,ha]
  · linarith only [p.small,p.total,hr,hj,hb ht]

end
end L128.Primary
#print axioms L128.Primary.Profile.general
#print axioms L128.Primary.Profile.upper
#print axioms L128.Primary.Profile.paid
