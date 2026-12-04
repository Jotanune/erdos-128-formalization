import Main_ColoredGeoMoments
import Main_ColoredExtensions
import Main_ColoredRootFields
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem marked_last_site (w : V I) (hw : capacities w) {n : ℕ} (a : V (Fin n→I))
    (non : ∀ u,0≤a u) (f : (Fin n→I)→I→ℝ) (cost : ∀ u,0≤average w (f u)) :
    0≤average (sample w (n+1)) (fun v=>a (dropSite v)*f (dropSite v) (v (Fin.last n))) := by
  rw [integrate_last w]
  have drop (u : Fin n→I) (v : I) : dropSite (Fin.snoc u v)=u:=by funext i;simp [dropSite]
  simp only [drop,Fin.snoc_last,avg_scale]
  exact sum_nonneg (fun u _=>mul_nonneg ((sample_law w hw n).1 u) (mul_nonneg (non u) (cost u)))

/-- Conditioning on the first four observations leaves the two independent
endpoints of each geometric price. The flag may include repeated vertices. -/
theorem localized_geo_row (A : M I) (sy : symm A) (w : V I) (hw : capacities w)
    (S : Finset I) (a : V (Fin 4→I)) (non : ∀ u,0≤a u) (c : PairKind→ℝ)
    (physical : 0≤∑ k,c k*geoValue A w S k) :
    0≤average (sample w 6) (fun v=>a (dropSite (dropSite v))*
      (∑ k,c k*geoSample A S k (v (Fin.last 4).castSucc,v (Fin.last 5)))) := by
  apply marked_last_pair w hw a non (fun _ i j=>∑ k,c k*geoSample A S k (i,j))
  intro u
  simpa only [geo_linear_mean A sy w hw S c] using physical

/-- Two local signs under any nonnegative five-site flag, with one more
independent draw. The degree bound is needed only for the second sign. -/
theorem localized_site_rows (A : M I) (sy : symm A) (diag : ∀ i,A i i=0)
    (w : V I) (hw : capacities w) (positive : ∀ i,0<w i) (S : Finset I)
    (minimum : ∀ U,insideCost A w S ≤ insideCost A w U) {cap : ℝ} (degree : ∀ i,row A w i≤cap)
    (a : V (Fin 5→I)) (non : ∀ u,0≤a u) :
    let gain (i j : I):=if (i∈S ↔ j∈S) then -A i j else A i j
    0≤average (sample w 6) (fun v=>a (dropSite v)*gain (v 0) (v 5)) ∧
    0≤average (sample w 6) (fun v=>a (dropSite v)*(cap-A (v 0) (v 5))) := by
  intro gain
  have min' (U : Finset I) : insideCost A w Sᶜ≤ insideCost A w U:=
    by simpa only [insideCost,compl_compl,add_comm] using minimum U
  have flip (i : I) : 0≤average w (gain i):=by
    let B:=if i∈S then Sᶜ else S
    have pay : row A w i≤2*row A (shore w B) i:=by
      by_cases h:i∈S
      · simpa only [B,if_pos h] using mincut_crossing sy (diag i) (s:=Sᶜ) (fun h'=>mem_compl.mp h' h) (positive i) min'
      · simpa only [B,if_neg h] using mincut_crossing sy (diag i) h (positive i) minimum
    have term j : w j*gain i j=(2:ℝ)*(A i j*shore w B j)-A i j*w j:=by
      by_cases hi:i∈S <;> by_cases hj:j∈S <;> simp [gain,B,hi,hj,shore] <;> ring
    change 0≤∑ j,w j*gain i j
    simp only [term,sum_sub_distrib,←mul_sum]
    exact sub_nonneg.mpr pay
  have fee (i : I) : 0≤average w (fun j=>cap-A i j):=by
    have term j : w j*(cap-A i j)=cap*w j-A i j*w j:=by ring
    change 0≤∑ j,w j*(cap-A i j)
    simp only [term,sum_sub_distrib,←mul_sum,hw.2,mul_one]
    exact sub_nonneg.mpr (degree i)
  exact ⟨marked_last_site w hw a non (fun u j=>gain (u 0) j) (fun u=>flip (u 0)),
    marked_last_site w hw a non (fun u j=>cap-A (u 0) j) (fun u=>fee (u 0))⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.marked_last_site
#print axioms SparseHalfSuite.ColoredCuts.localized_geo_row
#print axioms SparseHalfSuite.ColoredCuts.localized_site_rows
