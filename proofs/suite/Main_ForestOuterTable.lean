import Main_ForestOuterCorners
namespace SparseHalfSuite.Cuts
open Forest
noncomputable section

structure OuterRecord where
  xl : ℚ
  xh : ℚ
  zl : ℚ
  zh : ℚ
  il : ℚ
  ih : ℚ
  ll : ℚ
  lh : ℚ
deriving DecidableEq

def OuterRecord.box (b : OuterRecord) : Box := ⟨coord4 b.xl b.zl b.il b.ll,coord4 b.xh b.zh b.ih b.lh⟩
def qEnvelope (x : ℚ) : ℚ := if x≤3/8 then 3*x^2/2-5*x/4+9/32 else x*(1/2-x)/2

theorem cast_qEnvelope (x : ℚ) : (qEnvelope x : ℝ)=cutEnvelope x := by
  by_cases small : x≤3/8
  · have sx : (x:ℝ)≤3/8 := by rw [←show ((3/8:ℚ):ℝ)=3/8 by norm_num];exact Rat.cast_le.mpr small
    simp only [qEnvelope,if_pos small,cutEnvelope,if_pos sx,Completion.lowerEnvelope];push_cast;ring
  · have sx : ¬(x:ℝ)≤3/8 := by rw [←show ((3/8:ℚ):ℝ)=3/8 by norm_num];exact fun h=>small (Rat.cast_le.mp h)
    simp only [qEnvelope,if_neg small,cutEnvelope,if_neg sx];push_cast;ring

def OuterRecord.lowJ (b : OuterRecord) (T : ℚ) := 4*T*(1-b.xh)^2
def OuterRecord.highJ (b : OuterRecord) (T : ℚ) := min (2/47) (2/47+qEnvelope b.xl-T)
def OuterRecord.other (b : OuterRecord) (T : ℚ) := min (2/47) (2/47+qEnvelope b.xh-T)
def OuterRecord.corner (b : OuterRecord) (T : ℚ) :=
  min ((1-b.zl)*b.lowJ T+b.zl*b.other T) ((1-b.zh)*b.lowJ T+b.zh*b.other T)
def OuterRecord.cost (b : OuterRecord) (T : ℚ) := max b.il (T+b.corner T-qEnvelope b.xl)
def OuterRecord.price (b : OuterRecord) (T : ℚ) : ℚ :=
  if (1/25)/(1-1/42)^2<b.cost T then ((3197/10000)-(1/42)^2/2)/(2*(1-(1/42)^2)) else (3197/10000)/2
def OuterRecord.excludes (b : OuterRecord) (T : ℚ) : Bool := decide (
  0≤T ∧ 1/3≤b.xl ∧ b.xh≤1/2 ∧ 0≤b.zl ∧ b.zh≤1 ∧ b.ih≤2/47 ∧ 0≤b.ll ∧
   (b.highJ T<b.lowJ T ∨ b.ih<b.cost T ∨ b.price T<b.cost T+b.xl*(1-b.xl)*b.ll))

theorem record_corner_cast (b : OuterRecord) (T : ℚ) :
    (b.corner T:ℝ)=cornerJ T b.xh b.zl b.zh := by
  simp only [OuterRecord.corner,OuterRecord.lowJ,OuterRecord.other,cornerJ]
  push_cast; simp only [cast_qEnvelope]

theorem record_cost_cast (b : OuterRecord) (T : ℚ) :
    (b.cost T:ℝ)=max (b.il:ℝ) (T+cornerJ T b.xh b.zl b.zh-cutEnvelope b.xl) := by
  unfold OuterRecord.cost;push_cast;rw [record_corner_cast,cast_qEnvelope]

theorem record_excludes (b : OuterRecord) (T : ℚ) (ok : b.excludes T=true)
    {x z i L : ℝ} (point : InBox (coord4 x z i L) b.box) : ¬ForestOuter T x z i L := by
  intro phys
  have xspan := point 0;have zspan := point 1;have ispan := point 2;have Lspan := point 3
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xspan
  change (b.zl:ℝ)≤z ∧ z≤b.zh at zspan
  change (b.il:ℝ)≤ i ∧ i≤b.ih at ispan
  change (b.ll:ℝ)≤L ∧ L≤b.lh at Lspan
  obtain ⟨tp,x0,x3,z0,z3,i3,l0,guard⟩:=of_decide_eq_true ok
  have real := outer_corners phys (by exact_mod_cast tp) (by rw [←show ((1/3:ℚ):ℝ)=1/3 by norm_num];exact Rat.cast_le.mpr x0) xspan.1 xspan.2
    (by rw [←show ((1/2:ℚ):ℝ)=1/2 by norm_num];exact Rat.cast_le.mpr x3) ((by exact_mod_cast z0 : (0:ℝ)≤b.zl).trans zspan.1)
    zspan.1 zspan.2 (zspan.2.trans (by exact_mod_cast z3)) ispan.1 ispan.2
    (by rw [←show ((2/47:ℚ):ℝ)=2/47 by norm_num];exact Rat.cast_le.mpr i3) (by exact_mod_cast l0) Lspan.1
  obtain ⟨energy,cut,cross⟩:=real
  rcases guard with width|cost|density
  · have w : (b.highJ T:ℝ)<b.lowJ T := by exact_mod_cast width
    simp only [OuterRecord.highJ,OuterRecord.lowJ] at w
    push_cast at w;rw [cast_qEnvelope] at w;exact w.not_ge energy
  · have c : (b.ih:ℝ)<b.cost T := by exact_mod_cast cost
    rw [record_cost_cast] at c;exact c.not_ge cut
  · have val : (b.price T:ℝ)<(b.cost T:ℝ)+(b.xl:ℝ)*(1-(b.xl:ℝ))*(b.ll:ℝ) := by exact_mod_cast density
    unfold OuterRecord.price at val
    by_cases tilted : (1/25)/(1-1/42)^2<b.cost T
    · rw [if_pos tilted] at val
      have comp : ((1/25)/(1-1/42)^2:ℝ)<b.cost T := by rw [←show (((1/25)/(1-1/42)^2:ℚ):ℝ)=(1/25)/(1-1/42)^2 by norm_num];exact Rat.cast_lt.mpr tilted
      rw [record_cost_cast] at comp val
      rw [if_pos comp] at cross;push_cast at val;linarith only [cross,val]
    · rw [if_neg tilted] at val
      have comp : ¬((1/25)/(1-1/42)^2:ℝ)<b.cost T := by rw [←show (((1/25)/(1-1/42)^2:ℚ):ℝ)=(1/25)/(1-1/42)^2 by norm_num];exact fun h=>tilted (Rat.cast_lt.mp h)
      rw [record_cost_cast] at comp val
      rw [if_neg comp] at cross;push_cast at val;linarith only [cross,val]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cast_qEnvelope
#print axioms SparseHalfSuite.Cuts.record_corner_cast
#print axioms SparseHalfSuite.Cuts.record_cost_cast
#print axioms SparseHalfSuite.Cuts.record_excludes
