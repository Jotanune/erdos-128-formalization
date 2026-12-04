import Main_ColoredSignedPrices
import Main_ColoredArchivedPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Forest DegreeReduction PentagonGluing
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_pair_coordinates (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S : Finset I)
    {x z L : ℝ} (mass : value w S=x) (j : energy A (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (crossing : form A (shore w S) (shore w Sᶜ)=x*(1-x)*L):
    geoValue A w S=modelPair x (insideCost A w S) (shoreJ coloredThreshold x z) L:=by
  have split:=congrArg (fun v : V I=>∑ i,v i) (shore_decomposition w S)
  change (∑ i,(shore w S i+shore w Sᶜ i))=∑ i,w i at split
  simp only [sum_add_distrib, hw.2] at split
  have second : value w Sᶜ=1-x:=by
    simp only [show ∀ B : Finset I, (∑ i,shore w B i)=value w B by intro B; simp [shore,value], mass] at split
    linarith only [split]
  have pay:=R4Rounding.splitCost A sy (shore w S) (shore w Sᶜ) 1 1
  simp only [one_mul,one_pow,mul_one,shore_decomposition] at pay
  funext k;cases k <;> simp only [geoValue,modelPair,mass,second,j,crossing]
  unfold insideCost;linarith only [pay,crossing]

theorem archived_flag_prices (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S : Finset I)
    (r : CutPrices) (stored : r∈archiveScalarPrices) {x z L : ℝ}
    (mass : value w S=x) (j : energy A (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (crossing : form A (shore w S) (shore w Sᶜ)=x*(1-x)*L)
    (dom : PriceDomain r.region x z (insideCost A w S) L) :
    (∀ (s : ScalarRow) (a : V (Fin 4→I)), (∀ u,0≤a u) →
      0≤average (sample w 6) (fun v=>a (dropSite (dropSite v))*(∑ k,(scalarCoeffs r s k:ℝ)*
        geoSample A S k (v (Fin.last 4).castSucc,v (Fin.last 5))))) ∧
    (∀ (a : V (Fin 5→I)), (∀ u,0≤a u) →
      0≤average (sample w 6) (fun v=>a (dropSite v)*(markShore S (v (Fin.last 5))-(r.region.xl:ℝ))) ∧
      0≤average (sample w 6) (fun v=>a (dropSite v)*((r.region.xh:ℝ)-markShore S (v (Fin.last 5))))) := by
  have ok:=List.all_eq_true.mp archived_scalar_prices.2 r stored
  constructor
  · intro s a pos
    apply localized_geo_row A sy w hw S a pos
    rw [cut_pair_coordinates A sy w hw S mass j crossing,scalar_sign_expansion]
    exact scalar_sign_nonnegative r ok s dom
  · intro a pos
    have mx : average w (markShore S)=x:=by simpa [average,markShore,value,shore,mul_ite] using mass
    have avg (v : ℝ) : ∑ i,w i*v=v:=by rw [←sum_mul,hw.2,one_mul]
    have lower : (r.region.xl:ℝ)≤x:=(dom.membership 0).1
    have upper : x≤(r.region.xh:ℝ):=(dom.membership 0).2
    constructor
    · apply marked_last_site w hw a pos (fun _ i=>markShore S i-(r.region.xl:ℝ))
      intro u;change 0≤∑ i,w i*(markShore S i-_)
      simp only [mul_sub,sum_sub_distrib,avg]
      change (∑ i,w i*markShore S i)=x at mx
      rw [mx];exact sub_nonneg.mpr lower
    · apply marked_last_site w hw a pos (fun _ i=>(r.region.xh:ℝ)-markShore S i)
      intro u;change 0≤∑ i,w i*(_-markShore S i)
      simp only [mul_sub,sum_sub_distrib,avg]
      change (∑ i,w i*markShore S i)=x at mx
      rw [mx];exact sub_nonneg.mpr upper

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.cut_pair_coordinates
#print axioms SparseHalfSuite.ColoredCuts.archived_flag_prices
