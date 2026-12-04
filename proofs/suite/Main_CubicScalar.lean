import Main_CubicKernel
namespace SparseHalfSuite.CubicLaw
noncomputable section

def shortGap (x : ℝ) := (489/250)*x^0 + (-16504537/3081125)*x^1 + (127139/24649)*x^2 + (-51894/24649)*x^3 + (8649/24649)*x^4
theorem short_cell0 (x : ℝ) (low : (13/20)≤x) (high : x≤(3/4)) : 0≤shortGap x := by
  have lo : 0≤x-(13/20) := sub_nonneg.mpr low
  have hi : 0≤(3/4)-x := sub_nonneg.mpr high
  calc 0 ≤ (543774385/394384)*(x-(13/20))^0*((3/4)-x)^4 +
       (451653127/98596)*(x-(13/20))^1*((3/4)-x)^3 +
       (1116892339/197192)*(x-(13/20))^2*((3/4)-x)^2 +
       (304531079/98596)*(x-(13/20))^3*((3/4)-x)^1 +
       (247316145/394384)*(x-(13/20))^4*((3/4)-x)^0 := by positivity
       _ = shortGap x := by unfold shortGap;ring
theorem short_cell1 (x : ℝ) (low : (3/4)≤x) (high : x≤(7/8)) : 0≤shortGap x := by
  have lo : 0≤x-(3/4) := sub_nonneg.mpr low
  have hi : 0≤(7/8)-x := sub_nonneg.mpr high
  calc 0 ≤ (791411664/3081125)*(x-(3/4))^0*((7/8)-x)^4 +
       (2250207712/3081125)*(x-(3/4))^1*((7/8)-x)^3 +
       (2318696152/3081125)*(x-(3/4))^2*((7/8)-x)^2 +
       (1026468824/3081125)*(x-(3/4))^3*((7/8)-x)^1 +
       (33529969/616225)*(x-(3/4))^4*((7/8)-x)^0 := by positivity
       _ = shortGap x := by unfold shortGap;ring
theorem short_cell2 (x : ℝ) (low : (7/8)≤x) (high : x≤(15/16)) : 0≤shortGap x := by
  have lo : 0≤x-(7/8) := sub_nonneg.mpr low
  have hi : 0≤(15/16)-x := sub_nonneg.mpr high
  calc 0 ≤ (536479504/616225)*(x-(7/8))^0*((15/16)-x)^4 +
       (7882634528/3081125)*(x-(7/8))^1*((15/16)-x)^3 +
       (8534273464/3081125)*(x-(7/8))^2*((15/16)-x)^2 +
       (4106988424/3081125)*(x-(7/8))^3*((15/16)-x)^1 +
       (774033093/3081125)*(x-(7/8))^4*((15/16)-x)^0 := by positivity
       _ = shortGap x := by unfold shortGap;ring
theorem short_cell3 (x : ℝ) (low : (15/16)≤x) (high : x≤1) : 0≤shortGap x := by
  have lo : 0≤x-(15/16) := sub_nonneg.mpr low
  have hi : 0≤1-x := sub_nonneg.mpr high
  calc 0 ≤ (774033093/3081125)*(x-(15/16))^0*(1-x)^4 +
       (417055264/616225)*(x-(15/16))^1*(1-x)^3 +
       (2469137152/3081125)*(x-(15/16))^2*(1-x)^2 +
       (1739657216/3081125)*(x-(15/16))^3*(1-x)^1 +
       (582844416/3081125)*(x-(15/16))^4*(1-x)^0 := by positivity
       _ = shortGap x := by unfold shortGap;ring
theorem short_interval (x : ℝ) (low : (13/20)≤x) (high : x≤1) : 0≤shortGap x := by
  by_cases a0 : x≤(3/4)
  · exact short_cell0 x low a0
  by_cases a1 : x≤(7/8)
  · exact short_cell1 x (le_of_not_ge a0) a1
  by_cases a2 : x≤(15/16)
  · exact short_cell2 x (le_of_not_ge a1) a2
  exact short_cell3 x (le_of_not_ge a2) high

def middleGap (x : ℝ) := (-1/48)*x^0 + (1/6)*x^1 + (-13/48)*x^2 + (-49/1000)*x^3
theorem middle_cell0 (x : ℝ) (low : (1/3)≤x) (high : x≤(5/13)) : 0≤middleGap x := by
  have lo : 0≤x-(1/3) := sub_nonneg.mpr low
  have hi : 0≤(5/13)-x := sub_nonneg.mpr high
  calc 0 ≤ (41743/2000)*(x-(1/3))^0*((5/13)-x)^3 +
       (20449/400)*(x-(1/3))^1*((5/13)-x)^2 +
       (5343/160)*(x-(1/3))^2*((5/13)-x)^1 +
       (99/32)*(x-(1/3))^3*((5/13)-x)^0 := by positivity
       _ = middleGap x := by unfold middleGap;ring
theorem middle_interval (x : ℝ) (low : (1/3)≤x) (high : x≤(5/13)) : 0≤middleGap x := by
  exact middle_cell0 x low high

def lowDensityGap (x : ℝ) := (3/25)*x^0 + (-6/25)*x^1 + (-1/8)*x^2 + (163/500)*x^3
theorem lowDensity_cell0 (x : ℝ) (low : (1/2)≤x) (high : x≤(5/8)) : 0≤lowDensityGap x := by
  have lo : 0≤x-(1/2) := sub_nonneg.mpr low
  have hi : 0≤(5/8)-x := sub_nonneg.mpr high
  calc 0 ≤ (608/125)*(x-(1/2))^0*((5/8)-x)^3 +
       (172/25)*(x-(1/2))^1*((5/8)-x)^2 +
       (52/25)*(x-(1/2))^2*((5/8)-x)^1 +
       (39/100)*(x-(1/2))^3*((5/8)-x)^0 := by positivity
       _ = lowDensityGap x := by unfold lowDensityGap;ring
theorem lowDensity_cell1 (x : ℝ) (low : (5/8)≤x) (high : x≤(21/32)) : 0≤lowDensityGap x := by
  have lo : 0≤x-(5/8) := sub_nonneg.mpr low
  have hi : 0≤(21/32)-x := sub_nonneg.mpr high
  calc 0 ≤ (624/25)*(x-(5/8))^0*((21/32)-x)^3 +
       (1508/25)*(x-(5/8))^1*((21/32)-x)^2 +
       (1533/25)*(x-(5/8))^2*((21/32)-x)^1 +
       (13143/500)*(x-(5/8))^3*((21/32)-x)^0 := by positivity
       _ = lowDensityGap x := by unfold lowDensityGap;ring
theorem lowDensity_cell2 (x : ℝ) (low : (21/32)≤x) (high : x≤(3/4)) : 0≤lowDensityGap x := by
  have lo : 0≤x-(21/32) := sub_nonneg.mpr low
  have hi : 0≤(3/4)-x := sub_nonneg.mpr high
  calc 0 ≤ (4381/4500)*(x-(21/32))^0*((3/4)-x)^3 +
       (1826/375)*(x-(21/32))^1*((3/4)-x)^2 +
       (4624/375)*(x-(21/32))^2*((3/4)-x)^1 +
       (9856/1125)*(x-(21/32))^3*((3/4)-x)^0 := by positivity
       _ = lowDensityGap x := by unfold lowDensityGap;ring
theorem lowDensity_cell3 (x : ℝ) (low : (3/4)≤x) (high : x≤1) : 0≤lowDensityGap x := by
  have lo : 0≤x-(3/4) := sub_nonneg.mpr low
  have hi : 0≤1-x := sub_nonneg.mpr high
  calc 0 ≤ (231/500)*(x-(3/4))^0*(1-x)^3 +
       (837/250)*(x-(3/4))^1*(1-x)^2 +
       (968/125)*(x-(3/4))^2*(1-x)^1 +
       (648/125)*(x-(3/4))^3*(1-x)^0 := by positivity
       _ = lowDensityGap x := by unfold lowDensityGap;ring
theorem lowDensity_interval (x : ℝ) (low : (1/2)≤x) (high : x≤1) : 0≤lowDensityGap x := by
  by_cases a0 : x≤(5/8)
  · exact lowDensity_cell0 x low a0
  by_cases a1 : x≤(21/32)
  · exact lowDensity_cell1 x (le_of_not_ge a0) a1
  by_cases a2 : x≤(3/4)
  · exact lowDensity_cell2 x (le_of_not_ge a1) a2
  exact lowDensity_cell3 x (le_of_not_ge a2) high

def highDensityGap (x : ℝ) := (47/300)*x^0 + (-47/150)*x^1 + (-7/75)*x^2 + (163/500)*x^3
theorem highDensity_cell0 (x : ℝ) (low : (1/2)≤x) (high : x≤(5/8)) : 0≤highDensityGap x := by
  have lo : 0≤x-(1/2) := sub_nonneg.mpr low
  have hi : 0≤(5/8)-x := sub_nonneg.mpr high
  calc 0 ≤ (3344/375)*(x-(1/2))^0*((5/8)-x)^3 +
       (1228/75)*(x-(1/2))^1*((5/8)-x)^2 +
       (229/25)*(x-(1/2))^2*((5/8)-x)^1 +
       (203/100)*(x-(1/2))^3*((5/8)-x)^0 := by positivity
       _ = highDensityGap x := by unfold highDensityGap;ring
theorem highDensity_cell1 (x : ℝ) (low : (5/8)≤x) (high : x≤(3/4)) : 0≤highDensityGap x := by
  have lo : 0≤x-(5/8) := sub_nonneg.mpr low
  have hi : 0≤(3/4)-x := sub_nonneg.mpr high
  calc 0 ≤ (203/100)*(x-(5/8))^0*((3/4)-x)^3 +
       (151/50)*(x-(5/8))^1*((3/4)-x)^2 +
       (307/75)*(x-(5/8))^2*((3/4)-x)^1 +
       (1286/375)*(x-(5/8))^3*((3/4)-x)^0 := by positivity
       _ = highDensityGap x := by unfold highDensityGap;ring
theorem highDensity_cell2 (x : ℝ) (low : (3/4)≤x) (high : x≤1) : 0≤highDensityGap x := by
  have lo : 0≤x-(3/4) := sub_nonneg.mpr low
  have hi : 0≤1-x := sub_nonneg.mpr high
  calc 0 ≤ (643/1500)*(x-(3/4))^0*(1-x)^3 +
       (1063/375)*(x-(3/4))^1*(1-x)^2 +
       (868/125)*(x-(3/4))^2*(1-x)^1 +
       (608/125)*(x-(3/4))^3*(1-x)^0 := by positivity
       _ = highDensityGap x := by unfold highDensityGap;ring
theorem highDensity_interval (x : ℝ) (low : (1/2)≤x) (high : x≤1) : 0≤highDensityGap x := by
  by_cases a0 : x≤(5/8)
  · exact highDensity_cell0 x low a0
  by_cases a1 : x≤(3/4)
  · exact highDensity_cell1 x (le_of_not_ge a0) a1
  exact highDensity_cell2 x (le_of_not_ge a1) high
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.short_cell0
#print axioms SparseHalfSuite.CubicLaw.short_cell1
#print axioms SparseHalfSuite.CubicLaw.short_cell2
#print axioms SparseHalfSuite.CubicLaw.short_cell3
#print axioms SparseHalfSuite.CubicLaw.short_interval
#print axioms SparseHalfSuite.CubicLaw.middle_cell0
#print axioms SparseHalfSuite.CubicLaw.middle_interval
#print axioms SparseHalfSuite.CubicLaw.lowDensity_cell0
#print axioms SparseHalfSuite.CubicLaw.lowDensity_cell1
#print axioms SparseHalfSuite.CubicLaw.lowDensity_cell2
#print axioms SparseHalfSuite.CubicLaw.lowDensity_cell3
#print axioms SparseHalfSuite.CubicLaw.lowDensity_interval
#print axioms SparseHalfSuite.CubicLaw.highDensity_cell0
#print axioms SparseHalfSuite.CubicLaw.highDensity_cell1
#print axioms SparseHalfSuite.CubicLaw.highDensity_cell2
#print axioms SparseHalfSuite.CubicLaw.highDensity_interval
