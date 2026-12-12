import Chambers.Scalars
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 1500000

def basic : Poly := [(1080000,p),(2160000,j.times x),(-49680,o)]

def middle (s : Shape) (i n : ℕ) : Poly :=
  if i = 1 then
    if n = 23 then basic ++ [(1080000,(x.times x).times k)]
    else if s.west = false then
      if n = 24 then basic ++ [(640000,(x.times h).times h)]
      else basic ++ [(2160000,x.times k),(-1080000,k)] ++
        mult [(640000,o),(-640000,x)] (sq [(1,m),(-1,h)])
    else []
  else []

def rate (s : Shape) (i n : ℕ) : Poly :=
  if n = 0 then [(1080000,o)]
  else if n = 1 then [(1080000,x),(-1080000,x.times x)]
  else if n < 14 then
    scaled 540000 (mult (guardSign i (decide (8≤n))) (guardMass ((n-2)%6)))
  else if n < 21 then capacity (n-14)
  else if n < 23 then quoted s i (decide (n=22))
  else middle s i n

variable {z : State} {s : Shape} {i : ℕ}

theorem middle_ok (b : Feasible s z i) (n : ℕ) : 0 ≤ val z (middle s i n) := by
  unfold middle
  split
  next hi =>
    split
    · have h := b.test hi
      unfold target at h
      norm_num [basic]
      linarith only [h]
    · split
      next hw =>
        have a := (b.more hi hw).add
        have d := (b.more hi hw).drop
        unfold target at a d
        split
        · norm_num [basic]
          linarith only [a]
        · norm_num [basic]
          linarith only [d]
      · simp
  · simp

theorem rate_ok (b : Feasible s z i) (n : ℕ) : 0 ≤ val z (rate s i n) := by
  unfold rate
  split
  · norm_num
  split
  · norm_num
    linarith only [mul_nonneg b.x (sub_nonneg.mpr b.xc)]
  split
  · rw [val_scale, val_mult]
    exact mul_nonneg (by norm_num) (mul_nonneg (guardSign_ok b _) (guardMass_ok b.toBounds _))
  split
  · exact capacity_ok b.toBounds _
  split
  · exact quoted_ok b _
  · exact middle_ok b _

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.rate_ok
