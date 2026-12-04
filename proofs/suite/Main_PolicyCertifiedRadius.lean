import Main_PolicyArrayBounds
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def integerRadius (N α t : ℤ) := Box.ceilRatio (rootBound N 0 1024 11*unitScale) (α-t)
def widen (a : Box) (r : ℤ) : Box := ⟨a.lo-r,a.hi+r⟩

theorem rounded_radius {n : ℕ} (d F : Vec) (w rhs : V (Fin n)) (α t : ℤ)
    (lo : ∀ i : Fin n,0<(SpectralReplay.get d i.val).lo) (hd : VecTruth d w) (hF : VecTruth F rhs)
    (gap : t<α) (sq : let N:=residualBill F d n;N≤rootBound N 0 1024 11*rootBound N 0 1024 11) :
    Real.sqrt (metric w rhs rhs)/(((α:ℝ)/scale)-(t:ℝ)/scale)≤(integerRadius (residualBill F d n) α t:ℝ)/scale := by
  have pos i:=box_positive _ (hd.2 i) (lo i)
  have non : 0≤metric w rhs rhs := sum_nonneg fun i _=>div_nonneg (mul_self_nonneg _) (pos i).le
  rw [←sub_div]
  exact residual_radius _ _ _ _ non (vec_residual_budget F d rhs w hF hd lo) gap sq

theorem enclose_mode {n : ℕ} (trial d F : Vec) (x v w rhs : V (Fin n)) (α t : ℤ)
    (lo : ∀ i : Fin n,0<(SpectralReplay.get d i.val).lo) (hd : VecTruth d w) (hF : VecTruth F rhs) (truth : VecTruth trial x)
    (gap : t<α) (sq : let N:=residualBill F d n;N≤rootBound N 0 1024 11*rootBound N 0 1024 11)
    (close : ∀ i,|x i-v i|≤Real.sqrt (metric w rhs rhs)/(((α:ℝ)/scale)-(t:ℝ)/scale)) :
    VecTruth (trial.map (fun b=>widen b (integerRadius (residualBill F d n) α t))) v := by
  let r:=integerRadius (residualBill F d n) α t
  refine ⟨by simpa using truth.1,?_⟩
  intro i
  have h:=padded_box _ r (truth.2 i) ((close i).trans (rounded_radius d F w rhs α t lo hd hF gap sq))
  have valid : i.val<trial.size := truth.1.symm ▸ i.isLt
  simpa [SpectralReplay.get,widen,valid] using h

/-- Only degenerate trial intervals justify the magnitude test used by the interpreter. -/
theorem point_magnitude {a : Box} {x : ℝ} (h : Encloses a x) (point : a.lo=a.hi) :
    (a.mag:ℝ)=|x| * scale := by
  have exactValue : (a.lo:ℝ)=x*scale := le_antisymm h.1 (by simpa only [point] using h.2)
  change ((max (-a.lo) a.hi:ℤ):ℝ)=_
  rw [Int.cast_max,Int.cast_neg,←point,exactValue]
  calc
    max (-(x*scale)) (x*scale)=|x*scale| := by rw [abs_eq_max_neg,max_comm]
    _=|x| * scale := by rw [abs_mul,abs_of_pos scale_pos]

theorem nonzero_padded_mode {n : ℕ} (trial : Vec) (x v : V (Fin n)) (truth : VecTruth trial x) (r : ℤ)
    (point : ∀ i : Fin n,(SpectralReplay.get trial i.val).lo=(SpectralReplay.get trial i.val).hi)
    (pass : ∃ i : Fin n,r<(SpectralReplay.get trial i.val).mag)
    (bound : ∀ i,|x i-v i|≤(r:ℝ)/scale) : v≠0 := by
  obtain ⟨k,h⟩:=pass
  apply surviving_coordinate x v _ bound
  refine ⟨k,(div_lt_iff₀ scale_pos).mpr ?_⟩
  rw [←point_magnitude (truth.2 k) (point k)];exact_mod_cast h
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.rounded_radius
#print axioms SparseHalfSuite.ReplayBounds.enclose_mode
#print axioms SparseHalfSuite.ReplayBounds.point_magnitude
#print axioms SparseHalfSuite.ReplayBounds.nonzero_padded_mode

