import R3_MomentRegime
namespace R4Rounding
/-- m is the absolute bias of the one sign cut whose uncut weight is at most
the Goemans-Williamson average. Keeping the original Regional denominator
gives a density-only test, independently of the angular moment. -/
theorem densityTest (β P q m u Pmax qmax T : ℝ) (t0 : 0<T)
    (m0 : 0≤m) (pc : P≤Pmax) (qc : q≤qmax)
    (regional : 2*β*(1+m)^2≤u+P*m)
    (cut : u≤(1-439/500)*P+439/500*q/2)
    (gap : (Pmax-4*T)^2<8*T*(2*T-((1-439/500)*Pmax+439/500*qmax/2))) :
    β<T := by
  by_contra! h
  have b := mul_le_mul_of_nonneg_right (show 2*T≤2*β by linarith) (sq_nonneg (1+m))
  have p := mul_le_mul_of_nonneg_right pc m0
  have g : 2*T*(1+m)^2≤(1-439/500)*Pmax+439/500*qmax/2+Pmax*m:=by linarith only [b,regional,cut,p,pc,qc]
  have gg:=mul_le_mul_of_nonneg_left g (show 0≤8*T by linarith)
  nlinarith only [gg,gap,sq_nonneg (4*T*m-(Pmax-4*T))]
theorem densityRegimes (β P q m u : ℝ) (m0 : 0≤m) (qc : q≤7/100)
    (regional : 2*β*(1+m)^2≤u+P*m) (cut : u≤(1-439/500)*P+439/500*q/2) :
    (2*P≤237/1000 → β<3/125) ∧ (2*P≤245/1000 → β<489/20000) ∧
    (2*P≤246/1000 → β<49/2000) := by
  refine ⟨fun h=>densityTest _ _ _ _ _ (237/2000) _ _ (by norm_num) m0 (by linarith) qc regional cut (by norm_num),
    fun h=>densityTest _ _ _ _ _ (245/2000) _ _ (by norm_num) m0 (by linarith) qc regional cut (by norm_num),
    fun h=>densityTest _ _ _ _ _ (246/2000) _ _ (by norm_num) m0 (by linarith) qc regional cut (by norm_num)⟩
theorem uncutRegime (i P q : ℝ) (qc : q≤7/100) (p : 2*P≤19/100)
    (cut : i≤(1-439/500)*P+439/500*q/2) : i≤4232/100000 ∧ i<2/47 := by
  constructor <;> linarith
theorem envelopeSquare (P u m : ℝ) :
    P^2*(1+m)^2-4*(P-u)*(u+P*m)=(P*m-(P-2*u))^2 := by ring

/-- BCL's independent bound on total monochromatic edge weight can be used
on its own minimum cut with the same Regional construction. -/
theorem fixedCut (β P m u B I T : ℝ) (t0 : 0<T) (m0 : 0≤m)
    (pc : P≤B) (ic : u≤I) (regional : 2*β*(1+m)^2≤u+P*m)
    (gap : (B-4*T)^2<8*T*(2*T-I)) : β<T := by
  by_contra! h
  have b:=mul_le_mul_of_nonneg_right (show 2*T≤2*β by linarith) (sq_nonneg (1+m))
  have p:=mul_le_mul_of_nonneg_right pc m0
  have g : 2*T*(1+m)^2≤I+B*m:=by linarith only [b,regional,p,ic]
  have gg:=mul_le_mul_of_nonneg_left g (show 0≤8*T by linarith)
  nlinarith only [gg,gap,sq_nonneg (4*T*m-(B-4*T))]
theorem bclCutRegimes (β P m u : ℝ) (m0 : 0≤m) (ic : u≤2/47)
    (regional : 2*β*(1+m)^2≤u+P*m) :
    (2*P≤256/1000 → β<3/125) ∧ (2*P≤266/1000 → β<489/20000) := by
  exact ⟨fun h=>fixedCut _ _ _ _ (256/2000) _ _ (by norm_num) m0 (by linarith) ic regional (by norm_num),
         fun h=>fixedCut _ _ _ _ (266/2000) _ _ (by norm_num) m0 (by linarith) ic regional (by norm_num)⟩
#print axioms envelopeSquare
#print axioms bclCutRegimes
#print axioms densityTest
#print axioms densityRegimes
#print axioms uncutRegime
end R4Rounding
