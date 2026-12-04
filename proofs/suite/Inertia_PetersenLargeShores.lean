import Inertia_PetersenModels
import Inertia_PetersenBipartiteHalf
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem big_shores_half [Nontrivial I] [Nontrivial J] (table : CubicPanelCensus)
    {A : M ((I⊕J)×Fin 10)} {E : (I⊕J)→(I⊕J)→Prop} (model : Completed A E)
    (left : ∀ i k : I,¬E (.inl i) (.inl k)) (right : ∀ j k : J,¬E (.inr j) (.inr k))
    {w : V (I⊕J)} (law : capacities w) (big : (∑ j,w (.inr j))≤∑ i,w (.inl i))
    (heavyL : ∀ i,(8/15)*(1-w (.inl i))<∑ j,w (.inr j))
    (heavyR : ∀ j,(8/15)*(1-w (.inr j))<∑ i,w (.inl i)) :
    goodHands A w := by
  classical
  let p i := w (.inl i)
  let q j := w (.inr j)
  have pn i : 0≤p i := law.1 _
  have qn j : 0≤q j := law.1 _
  obtain ⟨r,_,top⟩ := exists_max_image univ p univ_nonempty
  obtain ⟨b,_,bot⟩ := exists_max_image univ q univ_nonempty
  obtain ⟨k,kr⟩ := exists_ne r
  obtain ⟨l,lb⟩ := exists_ne b
  have pair {K : Type} [Fintype K] [DecidableEq K] (f : V K) (nn : ∀ i,0≤f i) {s t : K} (ne : s≠t) :
      f s+f t≤∑ i,f i := by
    have low := single_le_sum (f:=f) (fun i _=>nn i) (mem_erase.mpr ⟨ne,mem_univ s⟩ : s∈univ.erase t)
    linarith only [low,sum_erase_add univ f (mem_univ t)]
  have total : (∑ i,p i)+(∑ j,q j)=1 := by rw [←law.2,Fintype.sum_sum_type]
  change (∑ j,q j)≤∑ i,p i at big
  change ∀ i,(8/15)*(1-p i)<∑ j,q j at heavyL
  change ∀ j,(8/15)*(1-q j)<∑ i,p i at heavyR
  choose C permit coeff using fun (i : I) (j : J)=>single_panel model (i:=.inl i) (j:=.inr j) (by simp)
  have respond i j : OptimalResponses (panelMatrix (C i j)) ∧ OptimalResponses (transposePanel (panelMatrix (C i j))) := by
    rcases permit i j with ok|zero
    · exact panel_response_of_census table ok
    · have eq : panelMatrix (C i j)=fun _ _=>0 := by funext s t;simp [panelMatrix,panelBits,zero]
      rw [eq];exact ⟨empty_panel_responses,empty_panel_responses⟩
  have row i j := cubic_panel_sums (permit i j)
  obtain ⟨g,five,paid⟩ := bipartite_physical_selection A model.symmetric model.diagonal
    (fun i k ne=>model.absent _ _ (fun h=>ne (Sum.inl.inj h)) (left i k))
    (fun j k ne=>model.absent _ _ (fun h=>ne (Sum.inr.inj h)) (right j k))
    (fun i j=>panelMatrix (C i j)) (fun i j s t=>(coeff i j s t).symm)
    p q pn qn r b (fun i=>top i (mem_univ i)) (fun j=>bot j (mem_univ j))
    (fun j=>(respond r j).1) (fun i=>(respond i b).2)
    (fun i j=>by obtain ⟨d,h,_,v⟩:=row i j;exact ⟨d,h,v⟩)
    (fun i j=>by obtain ⟨d,h,v,_⟩:=row i j;exact ⟨d,h,v⟩) total
    (by linarith only [total,big]) (by linarith only [heavyL r,heavyL k,pair p pn kr,total])
    (by linarith only [heavyL k,pair p pn kr,total]) (by linarith only [heavyR l,pair q qn lb,total])
  have eq : Sum.elim p q=w := by funext i;cases i <;> rfl
  exact ⟨g,five,eq ▸ paid⟩
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.big_shores_half
