import Main_ForestDegreeCoefficients
namespace SparseHalfSuite.Cuts.DirectPanels
open ForestArithmetic
noncomputable section

def cubicPurchase (f g : DegreeQuadratic) (s : LinearPrice) (h d : ℝ):=
  cubicValue (s.a*g.c) (h*f.c+s.b*g.c+s.a*g.b) (h*f.b+s.b*g.b+s.a*g.a)
    (h*f.a+s.b*g.a) d

/-- Each polynomial is tested against zero after subtracting the requested
budget from its intercept. The quotient candidate is available only at d>0. -/
def DegreeTests (f g : DegreeQuadratic) (s : LinearPrice) (high : Bool) (d h α : ℝ) : Prop:=
  (0≤s.atDegree d ∧
    ((endpointPolynomial f s ⟨1,0⟩).atDegree d≤0 ∨
     (endpointPolynomial f s ⟨α/h,-1/h⟩).atDegree d≤0 ∨
     (high=false ∧ (endpointPolynomial f s ⟨1/2,0⟩).atDegree d≤0) ∨
     (0<d ∧ cubicPurchase f g s h d≤0))) ∨
  (s.atDegree d≤0 ∧
    ((endpointPolynomial f s ⟨0,1/h⟩).atDegree d≤0 ∨
     (high=true ∧ (endpointPolynomial f s ⟨1/2,0⟩).atDegree d≤0))) ∨
  (∃ l u A B F P : ℝ,l≤priceLower high d h ∧ priceUpper high d h α≤u ∧
     A≤s.atDegree d ∧ s.atDegree d≤B ∧ f.atDegree d≤F ∧
     A*l≤P ∧ A*u≤P ∧ B*l≤P ∧ B*u≤P ∧ F+P≤0)

theorem product_corners {a b l u x y p : ℝ} (ax : a≤x) (xb : x≤b)
    (ly : l≤y) (yu : y≤u) (al : a*l≤p) (au : a*u≤p) (bl : b*l≤p) (bu : b*u≤p) : x*y≤p := by
  rcases le_or_gt 0 y with pos|neg
  · apply (mul_le_mul_of_nonneg_right xb pos).trans
    rcases le_or_gt 0 b with bp|bn
    · exact (mul_le_mul_of_nonneg_left yu bp).trans bu
    · exact (mul_le_mul_of_nonpos_left ly bn.le).trans bl
  · apply (mul_le_mul_of_nonpos_right ax neg.le).trans
    rcases le_or_gt 0 a with ap|an
    · exact (mul_le_mul_of_nonneg_left yu ap).trans au
    · exact (mul_le_mul_of_nonpos_left ly an.le).trans al

theorem scalar_degree_tests (f g : DegreeQuadratic) (s : LinearPrice) (high : Bool) (d h α : ℝ)
    (span : priceLower high d h≤priceUpper high d h α) (test : DegreeTests f g s high d h α) :
    (0≤s.atDegree d ∧ (f.atDegree d+s.atDegree d*priceUpper high d h α≤0 ∨
       (0<d ∧ d*h*f.atDegree d+s.atDegree d*g.atDegree d≤0))) ∨
    (s.atDegree d≤0 ∧ f.atDegree d+s.atDegree d*priceLower high d h≤0) := by
  have up : priceUpper high d h α≤min 1 ((α-d)/h):=by cases high <;> simp [priceUpper]
  have low : d/h≤priceLower high d h:=by cases high <;> simp [priceLower]
  have value (a b : ℝ): (endpointPolynomial f s ⟨a,b⟩).atDegree d=f.atDegree d+s.atDegree d*(a+b*d):=endpoint_coefficients _ _ _ _
  rcases test with ⟨pos,one|cap|half|tail⟩|⟨neg,flip|half⟩|⟨l,u,A,B,F,P,left,right,al,br,fc,pa,pb,pc,pd,budget⟩
  · rw [value] at one;simp only [zero_mul,add_zero] at one
    exact Or.inl ⟨pos,Or.inl ((add_le_add_left (mul_le_mul_of_nonneg_left (up.trans (min_le_left _ _)) pos) _).trans one)⟩
  · rw [value,show α/h+ -1/h*d=(α-d)/h by ring] at cap
    exact Or.inl ⟨pos,Or.inl ((add_le_add_left (mul_le_mul_of_nonneg_left (up.trans (min_le_right _ _)) pos) _).trans cap)⟩
  · obtain ⟨hi,q⟩:=half
    rw [value] at q;simp only [zero_mul,add_zero] at q
    have le : priceUpper high d h α≤1/2:=by rw [hi];apply min_le_left
    exact Or.inl ⟨pos,Or.inl ((add_le_add_left (mul_le_mul_of_nonneg_left le pos) _).trans q)⟩
  · exact Or.inl ⟨pos,Or.inr ⟨tail.1,by simpa only [cubicPurchase,purchase_cubic_coefficients] using tail.2⟩⟩
  · rw [value,show (0:ℝ)+1/h*d=d/h by ring] at flip
    exact Or.inr ⟨neg,((add_le_add_left (mul_le_mul_of_nonpos_left low neg) _).trans flip)⟩
  · obtain ⟨hi,q⟩:=half
    rw [value] at q;simp only [zero_mul,add_zero] at q
    have le : 1/2≤priceLower high d h:=by rw [hi];apply le_max_left
    exact Or.inr ⟨neg,((add_le_add_left (mul_le_mul_of_nonpos_left le neg) _).trans q)⟩
  · rcases le_or_gt 0 (s.atDegree d) with pos|neg
    · exact Or.inl ⟨pos,Or.inl ((add_le_add fc (product_corners al br (left.trans span) right pa pb pc pd)).trans budget)⟩
    · exact Or.inr ⟨neg.le,((add_le_add fc (product_corners al br left (span.trans right) pa pb pc pd)).trans budget)⟩

theorem degree_receipt_of_tests (w : Multipliers) (o : ForestObservable) (z : CutAmounts) (cap : ℝ)
    (checked : ∀ d,0≤d → d≤((3673/10000)/z.y)/2 → ∀ high : Bool,
      priceLower high d z.h≤priceUpper high d z.h ((3673/10000)/z.y) →
      ∃ z₀ z₁,max 0 (z.q-d)=z₀+z₁*d ∧ DegreeTests
        (degreeIntercept w.realRow o high z.r z.L (dualSlope z) (4*z.t) z.p (z.price cap) (z.slope cap)
          (allowance o w.realRow z) z₀ z₁)
        (tailQuadratic z.h (z.price cap) (z.slope cap) (4*z.t) z₀ z₁)
        (degreeSlope w.realRow o high z.r z.h) high d z.h ((3673/10000)/z.y)) : degreeReceipt w o z cap := by
  intro d dn dc high span
  obtain ⟨z₀,z₁,hinge,tests⟩:=checked d dn dc high span
  have h:=scalar_degree_tests _ _ _ high d z.h _ span tests
  rw [intercept_coefficients _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinge,slope_coefficients,
      tail_coefficients _ _ _ _ _ _ _ _ hinge] at h
  dsimp only
  rcases h with ⟨pos,plain|⟨dp,purchase⟩⟩|⟨neg,plain⟩
  · exact Or.inl ⟨pos,Or.inl (by linarith only [plain])⟩
  · exact Or.inl ⟨pos,Or.inr ⟨dp,by nlinarith only [purchase]⟩⟩
  · exact Or.inr ⟨neg,by linarith only [plain]⟩
end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.product_corners
#print axioms SparseHalfSuite.Cuts.DirectPanels.scalar_degree_tests
#print axioms SparseHalfSuite.Cuts.DirectPanels.degree_receipt_of_tests
