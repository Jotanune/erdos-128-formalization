import Main_ColoredExtensions
import Main_FractionalCut
import Main_ColoredSecondaryPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def edgePrice (A : M I) (a b : V I) (p : I×I):=A p.1 p.2*a p.1*b p.2
omit [DecidableEq I] in
theorem edge_price_mean (A : M I) (w a b : V I) :
    average (productLaw w w) (edgePrice A a b)=form A (fun i=>w i*a i) (fun i=>w i*b i) := by
  change (∑ p:I×I,w p.1*w p.2*(A p.1 p.2*a p.1*b p.2))=_
  rw [Fintype.sum_prod_type];unfold form row;simp only [mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

def fracPrice (A : M I) (a : V I) (p : I×I):=
  (edgePrice A a a p+edgePrice A (fun j=>1-a j) (fun j=>1-a j) p)/2

omit [DecidableEq I] in
theorem fraction_price_mean (A : M I) (w a : V I) :
    average (productLaw w w) (fracPrice A a)=splitBill A w (fun i=>w i*a i) := by
  have eq : fracPrice A a=(fun p=>(1/2:ℝ)*(edgePrice A a a+edgePrice A (fun i=>1-a i) (fun i=>1-a i)) p):=by
    funext p;simp only [fracPrice,Pi.add_apply];ring
  rw [eq,avg_scale,map_add,edge_price_mean,edge_price_mean]
  have complement : (fun i=>w i*(1-a i))=(fun i=>w i-w i*a i):=by funext i;ring
  rw [complement];unfold splitBill energy R4Rounding.cost;ring

theorem flagged_cut_row (A : M I) (sy : symm A) (diag : ∀ i,A i i=0) (w : V I) (hw : capacities w) (S : Finset I)
    (minimum : ∀ U,insideCost A w S ≤ insideCost A w U) {n : ℕ} (mark : V (Fin n→I)) (non : ∀ u,0≤mark u)
    (f : (Fin n→I)→V I) (box : ∀ u i,0≤f u i ∧ f u i≤1) :
    let score u p:=fracPrice A (f u) p-diagPrice A S p-diagPrice A Sᶜ p
    0≤average (sample w (n+2)) (fun v=>mark (dropSite (dropSite v))*
      score (dropSite (dropSite v)) (v (Fin.last n).castSucc,v (Fin.last (n+1)))) := by
  intro score
  apply marked_last_pair w hw mark non (fun u i j=>score u (i,j))
  intro u
  change 0≤average (productLaw w w) (fracPrice A (f u)-diagPrice A S-diagPrice A Sᶜ)
  rw [map_sub,map_sub,fraction_price_mean,diag_price_mean,diag_price_mean]
  have cap (i : I) : 0≤w i*f u i ∧ w i*f u i≤w i:=
    ⟨mul_nonneg (hw.1 i) (box u i).1,mul_le_of_le_one_right (hw.1 i) (box u i).2⟩
  obtain ⟨U,price⟩:=round_fractional_cut A sy diag w (fun i=>w i*f u i) cap
  have comparison:= (minimum U).trans price
  unfold insideCost at comparison;linarith only [comparison]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.edge_price_mean
#print axioms SparseHalfSuite.ColoredCuts.fraction_price_mean
#print axioms SparseHalfSuite.ColoredCuts.flagged_cut_row
