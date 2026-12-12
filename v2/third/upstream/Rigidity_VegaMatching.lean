import Rigidity_VegaOffers
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {K : Type} [Fintype K]

theorem three_sum (a b c : Fin 3) (ab : a≠b) (ac : a≠c) (bc : b≠c) (f : Fin 3→ℝ) :
    (∑ i,f i)=f a+f b+f c := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | (norm_num at ab ac bc ⊢;ring;rfl)

def isolate (zone : K→Fin 3) (u : V K) (j : Fin 3) (i : K) := if zone i=j then u i else 0

theorem isolated_energy (A : M K) (zone : K→Fin 3) (pure : ∀ i j,zone i=zone j → A i j=0)
    (u : V K) (k : Fin 3) : energy A (isolate zone u k)=0 := by
  let f:=isolate zone u k
  have one i : f i*row A f i=0 := by
    by_cases inside : zone i=k
    · have off : row A f i=0 := sum_eq_zero fun j _=>by
        by_cases cover : zone j=k
        · rw [pure i j (inside.trans cover.symm),zero_mul]
        · simp [f,isolate,cover]
      rw [off,mul_zero]
    · simp [f,isolate,inside]
  change (∑ i,f i*row A f i)/2=0;simp only [one,sum_const_zero,zero_div]

theorem matching_offer (A : M K) (zone : K→Fin 3) (u : V K) (P : Fin 3→ℝ)
    (pure : ∀ i j,zone i=zone j → A i j=0) (un : ∀ i,0≤u i) (pn : ∀ j,0≤P j)
    (law : capacities (profile u P P 0 0)) (k l m : Fin 3) (kl : k≠l) (km : k≠m) (lm : l≠m)
    (cap : zonal zone u k≤1/2) (room : 1/2≤zonal zone u k+2*P l+2*P m) :
    beta (matrix A zone) (profile u P P 0 0)≤P l*max 0 (1/2-zonal zone u k-2*P l) := by
  obtain ⟨v,t,vb,tb,mass,cost⟩:=matching_allocation cap (pn l) (pn m) room
  let H (i : Fin 3):=if i=l then v else if i=m then t else 0
  let f:=isolate zone u k
  have edge : ∀ i,0≤H i ∧ H i≤P i := by
    intro i;by_cases il : i=l
    · subst i;simpa [H] using vb
    · by_cases im : i=m
      · subst i;simpa [H,lm.symm] using tb
      · simp [H,il,im,pn]
  have supply : ∀ i,0≤f i ∧ f i≤u i := by
    intro i;by_cases h : zone i=k <;> simp [f,isolate,h,un]
  have s : (∑ i,H i)=v+t := by
    rw [three_sum k l m kl km lm];simp [H,kl,km,lm.symm]
  have uMass : (∑ i,f i)=zonal zone u k := rfl
  have half:=profile_half supply edge edge (x:=0) (y:=0) (a:=0) (b:=0) ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩
    (by rw [uMass,s];linarith only [mass])
  have buy:=beta_le (A:=matrix A zone) law half
  rw [profile_energy,zone_integral,show energy A f=0 from isolated_energy A zone pure u k] at buy
  have crossing : (∑ i,f i*(H (zone i)+H (zone i)))=0 := sum_eq_zero fun i _=>by
    by_cases h : zone i=k <;> simp [f,isolate,h,H,kl,km]
  have external : (∑ i,H i*((∑ j,H j)-H i))=2*v*t := by
    rw [s,three_sum k l m kl km lm];simp [H,kl,km,lm.symm];ring
  rw [crossing,external] at buy;linarith only [buy,cost]
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.three_sum
#print axioms SparseHalfSuite.Graphon.Vega.isolated_energy
#print axioms SparseHalfSuite.Graphon.Vega.matching_offer
