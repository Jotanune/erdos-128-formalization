import Rigidity_VegaMatching
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {K : Type} [Fintype K]

theorem sort_three (R : Fin 3→ℝ) : ∃ k l m : Fin 3,k≠l ∧ k≠m ∧ l≠m ∧ R m≤R l ∧ R l≤R k := by
  rcases le_total (R 0) (R 1) with a|a
  · rcases le_total (R 1) (R 2) with b|b
    · exact ⟨2,1,0,by decide,by decide,by decide,a,b⟩
    · rcases le_total (R 0) (R 2) with c|c
      · exact ⟨1,2,0,by decide,by decide,by decide,c,b⟩
      · exact ⟨1,0,2,by decide,by decide,by decide,c,a⟩
  · rcases le_total (R 0) (R 2) with b|b
    · exact ⟨2,0,1,by decide,by decide,by decide,a,b⟩
    · rcases le_total (R 1) (R 2) with c|c
      · exact ⟨0,2,1,by decide,by decide,by decide,c,b⟩
      · exact ⟨0,1,2,by decide,by decide,by decide,c,a⟩

/-- All six external capacities are tied in opposite pairs; any core site
may have zero capacity. The sparse-half input concerns the core alone. -/
theorem paired_frame (A : M K) (zone : K→Fin 3) (pure : ∀ i j,zone i=zone j → A i j=0)
    (u : V K) (nn : ∀ i,0≤u i) (cap : (∑ i,u i)≤1/3)
    (hand : coreHand A u) :
    let C:=∑ i,u i
    let P i:=zonal zone u i+(1-3*C)/6
    beta (matrix A zone) (profile u P P 0 0)≤81/4175 := by
  intro C P
  let R:=zonal zone u
  let τ:=(1-3*C)/6
  have rn i : 0≤R i := sum_nonneg fun k _=>by by_cases same : zone k=i <;> simp [same,nn]
  have tn : 0≤τ := by dsimp [τ,C];linarith only [cap]
  have pn i : 0≤P i := add_nonneg (rn i) tn
  have sum : (∑ i,R i)=C := zone_mass zone u
  have ps : (∑ i,P i)=C+3*τ := by change (∑ i,(R i+τ))=_;rw [sum_add_distrib,sum];simp
  have law:=profile_capacity nn pn pn (x:=0) (y:=0) (by norm_num) (by norm_num)
    (by rw [ps];change C+(C+3*τ)+(C+3*τ)+0+0=1;dsimp [τ];ring)
  obtain ⟨k,l,m,kl,km,lm,ml,lk⟩:=sort_three R
  have order : C=R k+R l+R m := sum.symm.trans (three_sum k l m kl km lm _)
  have covers (i : Fin 3) : i=k ∨ i=l ∨ i=m := by
    by_contra! h
    obtain ⟨a,b,c⟩:=h
    have test:=three_sum k l m kl km lm (fun j=>if i=j then 1 else 0)
    simp [a,b,c] at test
  have top i : P i≤R k+τ := by
    change R i+τ≤R k+τ
    apply add_le_add_right
    rcases covers i with h|h|h
    · exact h ▸ le_rfl
    · exact h ▸ lk
    · exact h ▸ (ml.trans lk)
  have g : R l≤1/6 := by dsimp [C] at order;linarith only [order,cap,lk,rn m]
  apply paired_envelope (r:=R k) (g:=R l) (q:=R m) (rn m) ml lk order cap
  · exact core_offer A zone u P law pn hand top
  · intro small
    have room : 1/2≤R k+2*P l+2*P m := by change 1/2≤R k+2*(R l+τ)+2*(R m+τ);dsimp [τ];linarith only [small,order]
    have buy:=matching_offer A zone u P pure nn pn law k l m kl km lm (by linarith only [small]) room
    have id : 1/2-R k-2*P l=1/6-R l+R m := by change 1/2-R k-2*(R l+τ)=_;dsimp [τ];linarith only [order]
    change _≤P l*max 0 (1/2-R k-2*P l) at buy
    rw [id,max_eq_right (show 0≤1/6-R l+R m by linarith only [g,rn m])] at buy
    exact buy
  · intro _
    have room : 1/2≤R l+2*P k+2*P m := by change 1/2≤R l+2*(R k+τ)+2*(R m+τ);dsimp [τ];linarith only [g,order]
    have buy:=matching_offer A zone u P pure nn pn law l k m kl.symm lm km (by linarith only [g]) room
    have id : 1/2-R l-2*P k=1/6-R k+R m := by change 1/2-R l-2*(R k+τ)=_;dsimp [τ];linarith only [order]
    change _≤P k*max 0 (1/2-R l-2*P k) at buy;rw [id] at buy;exact buy
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.sort_three
#print axioms SparseHalfSuite.Graphon.Vega.paired_frame
