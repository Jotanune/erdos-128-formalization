import Main_ForestPhysicalDegreeTape
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ}

def leftPrice (high : Bool) (lo hhi : ℚ):ℚ:=if high then max (1/2) (lo/hhi) else lo/hhi
def rightPrice (high : Bool) (lo hlo αhi : ℚ):ℚ:=
  let u:=min 1 (max 0 (αhi-lo)/hlo)
  if high then u else min (1/2) u

theorem price_rectangle (high : Bool) (lo hlo hhi αhi : ℚ) (d h α : ℝ)
    (non : 0≤lo) (hp : 0<hlo) (dl : (lo:ℝ)≤d) (hl : (hlo:ℝ)≤h) (hh : h≤(hhi:ℝ))
    (cap : α≤(αhi:ℝ)) :
    (leftPrice high lo hhi:ℝ)≤priceLower high d h ∧ priceUpper high d h α≤(rightPrice high lo hlo αhi:ℝ):=by
  have pos : (0:ℝ)<hlo:=by exact_mod_cast hp
  have p:=pos.trans_le hl
  have ph:=p.trans_le hh
  have lower:(lo:ℝ)/(hhi:ℝ)≤d/h:=
    (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr non) p hh).trans (div_le_div_of_nonneg_right dl p.le)
  have cut : α-d≤max 0 ((αhi:ℝ)-lo):=(sub_le_sub cap dl).trans (le_max_right _ _)
  have upstairs:= (div_le_div_of_nonneg_right cut p.le).trans
    (div_le_div_of_nonneg_left (le_max_left 0 ((αhi:ℝ)-lo)) pos hl)
  have base:=min_le_min (le_refl (1:ℝ)) upstairs
  cases high <;>
    simp only [leftPrice,rightPrice,priceLower,priceUpper,Bool.false_eq_true,if_false,if_true] <;> push_cast <;>
    first | exact ⟨lower,min_le_min le_rfl base⟩ | exact ⟨max_le_max le_rfl lower,base⟩

def mixedCheck (m : Method (n:=n)) (f : Quadratic n) (s : Linear n) (box : Fin n→QInterval)
    (lo hi l u A B F : ℚ):Bool:=
  ((m.quad f.coeffs box lo hi F && m.quad (signPolynomial s true).coeffs box lo hi (-A)) &&
    m.quad (signPolynomial s false).coeffs box lo hi B) &&
    decide (F+max (max (A*l) (A*u)) (max (B*l) (B*u))≤0)

theorem mixed_check_sound (m : Method (n:=n)) (f : Quadratic n) (s : Linear n) (g : DegreeQuadratic)
    (box : Fin n→QInterval) (lo hi l u A B F : ℚ) (v : Fin n→ℝ) (bv : BoxContains box v)
    (high : Bool) (d h α : ℝ) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ))
    (left : (l:ℝ)≤priceLower high d h) (right : priceUpper high d h α≤(u:ℝ))
    (checked : mixedCheck m f s box lo hi l u A B F=true) : DegreeTests (f.eval v) g (s.eval v) high d h α:=by
  simp only [mixedCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  have fB:=quad_sound m f box lo hi F v bv d hd checked.1.1.1
  have al:=quad_sound m (signPolynomial s true) box lo hi (-A) v bv d hd checked.1.1.2
  have bu:=quad_sound m (signPolynomial s false) box lo hi B v bv d hd checked.1.2
  have le : (A:ℝ)≤(s.eval v).atDegree d:=by
    simp [signPolynomial,Quadratic.eval,DegreeQuadratic.atDegree,quadraticValue] at al
    change (A:ℝ)≤s.c.eval v+s.b.eval v*d;linarith only [al]
  have up : (s.eval v).atDegree d≤(B:ℝ):=by
    simpa [signPolynomial,Quadratic.eval,DegreeQuadratic.atDegree,quadraticValue,Linear.eval,LinearPrice.atDegree] using bu
  let P:=max (max (A*l) (A*u)) (max (B*l) (B*u))
  have p1:A*l≤P:=(le_max_left _ _).trans (le_max_left _ _)
  have p2:A*u≤P:=(le_max_right _ _).trans (le_max_left _ _)
  have p3:B*l≤P:=(le_max_left _ _).trans (le_max_right _ _)
  have p4:B*u≤P:=(le_max_right _ _).trans (le_max_right _ _)
  refine Or.inr (Or.inr ⟨l,u,A,B,F,P,left,right,le,up,fB,?_,?_,?_,?_,?_⟩)
  · exact_mod_cast p1
  · exact_mod_cast p2
  · exact_mod_cast p3
  · exact_mod_cast p4
  · have final:F+P≤0:=checked.2;exact_mod_cast final

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.price_rectangle
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.mixed_check_sound
