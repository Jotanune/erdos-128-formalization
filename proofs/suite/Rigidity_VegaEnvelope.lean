import Rigidity_FiniteMarkedLimit
namespace SparseHalfSuite.Graphon.Vega
noncomputable section

/-- Two purchases isolate a zone and use the matching on the four external
sites. The comparison at the crossing is rational. -/
theorem paired_envelope {b C r g q : ℝ} (q0 : 0≤q) (qg : q≤g) (gr : g≤r)
    (total : C=r+g+q) (maxC : C≤1/3)
    (core : b≤C^2/50+C*(r+(1-3*C)/6)/2)
    (largest : r≤1/6 → b≤(g+(1-3*C)/6)*(1/6-g+q))
    (middle : r>1/6 → b≤(r+(1-3*C)/6)*max 0 (1/6-r+q)) :
    b≤81/4175 := by
  let A (t : ℝ):=25*(1+6*t)^2/3312
  let R (t : ℝ):=(1-3*t)/36
  have r0:=q0.trans (qg.trans gr)
  have c0 : 0≤C := by linarith
  by_cases small : r≤1/6
  · have a : b≤A r := by
      dsimp [A];nlinarith only [core,sq_nonneg (C-25*(1+6*r)/138)]
    have t : b≤R r := by
      dsimp [R];rw [total] at *
      nlinarith only [largest small,mul_nonneg (sub_nonneg.mpr qg) (show 0≤1-6*r by linarith only [small]),sq_nonneg (g-q)]
    by_cases cut : r≤1259/12525
    · have h:=pow_le_pow_left₀ (show 0≤1+6*r by linarith) (show 1+6*r≤1+6*(1259/12525:ℝ) by linarith only [cut]) 2
      dsimp [A] at a;nlinarith only [h,a]
    · dsimp [R] at t;linarith
  · have compare:=middle (lt_of_not_ge small)
    by_cases d : 1/6≤r-q
    · rw [max_eq_left (show 1/6-r+q≤0 by linarith only [d])] at compare;linarith only [compare]
    · rw [max_eq_right (show 0≤1/6-r+q by linarith only [le_of_not_ge d])] at compare
      let D:=r-q
      let L:=1/4-C/2
      have l0 : 0≤L := by dsimp [L];linarith
      have D0 : 0≤D := sub_nonneg.mpr (qg.trans gr)
      have ld : L≤D := by dsimp [L,D];linarith only [total,small,qg]
      have new : b≤(1-C+4*D)*(1-6*D)/36 := by
        dsimp [D];nlinarith only [compare,mul_nonneg (sub_nonneg.mpr qg) (show 0≤1/6-r+q by linarith only [le_of_not_ge d]),total,
          congrArg (fun t : ℝ=>t*(1/6-r+q)) total]
      have neg : 0≤(D-L)*(2-6*C+24*(D+L)) := mul_nonneg (sub_nonneg.mpr ld) (by linarith only [maxC,D0,l0])
      have reduced : b≤(1-C+4*L)*(1-6*L)/36 := by nlinarith only [new,neg]
      dsimp [L] at reduced
      nlinarith only [reduced,mul_nonneg (show 0≤1-3*C by linarith only [maxC]) (show 0≤1-2*C by linarith only [maxC])]

end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.paired_envelope
