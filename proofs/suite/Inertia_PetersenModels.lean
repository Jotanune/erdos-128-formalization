import Inertia_PetersenCensus
import Inertia_PieceCentering
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

/-- Every present interface is completed to a cubic binary panel. The
relation is on the pieces, whose internal graph is fixed. -/
structure Completed (A : M (I×Fin 10)) (E : I→I→Prop) : Prop where
  symmetric : symm A
  diagonal : ∀ i s t,A (i,s) (i,t)=realMatrix Petersen.adjacent s t
  present : ∀ i j,E i j → ∃ C,CubicPanel C ∧ ∀ s t,A (i,s) (j,t)=panelMatrix C s t
  absent : ∀ i j,i≠j → ¬E i j → ∀ s t,A (i,s) (j,t)=0

def goodHands (A : M (I×Fin 10)) (p : V I) := ∃ g : I→V (Fin 10),
  (∀ i,Five (g i)) ∧ energy A (pieceDraw p g)≤1/50

def pullPanels (e : J→I) (A : M (I×Fin 10)) (x y : J×Fin 10) := A (e x.1,x.2) (e y.1,y.2)

omit [Fintype I] [Fintype J] in
theorem Completed.pull {A : M (I×Fin 10)} {E : I→I→Prop} (h : Completed A E)
    (e : J→I) (inj : Function.Injective e) :
    Completed (pullPanels e A) (fun u v=>E (e u) (e v)) where
  symmetric _ _ := h.symmetric _ _
  diagonal i := h.diagonal (e i)
  present i j := h.present (e i) (e j)
  absent i j ne := h.absent (e i) (e j) (fun eq=>ne (inj eq))

theorem reindex_bill (e : J≃I) (A : M (I×Fin 10)) (p : V I) (g : I→V (Fin 10)) :
    energy (pullPanels e A) (pieceDraw (p ∘ e) (g ∘ e))=energy A (pieceDraw p g) := by
  have x := piece_bill (pullPanels e A) (p ∘ e) (g ∘ e)
  have y := piece_bill A p g
  let f i k := p i*p k*panel A g i k
  change 100*_= (∑ i,∑ k,f (e i) (e k))/2 at x
  simp_rw [e.sum_comp (f _)] at x
  rw [e.sum_comp (fun i=>∑ k,f i k)] at x
  linarith only [x,y]

theorem goodHands_reindex (e : J≃I) {A : M (I×Fin 10)} {p : V I}
    (h : goodHands (pullPanels e A) (p ∘ e)) : goodHands A p := by
  obtain ⟨g,five,paid⟩ := h
  let v := g ∘ e.symm
  have up : v ∘ e=g := by funext j;simp [v]
  refine ⟨v,fun i=>five _,?_⟩
  rw [←reindex_bill e A p v,up];exact paid

omit [Fintype I] in
theorem single_panel {A : M (I×Fin 10)} {E : I→I→Prop} (h : Completed A E)
    {i j : I} (ne : i≠j) :
    ∃ C,(CubicPanel C ∨ ∀ s t,C s t=false) ∧ ∀ s t,A (i,s) (j,t)=panelMatrix C s t := by
  classical
  by_cases edge : E i j
  · obtain ⟨c,ok,eq⟩ := h.present i j edge;exact ⟨c,.inl ok,eq⟩
  · exact ⟨fun _ _=>false,.inr (fun _ _=>rfl),fun s t=>by simp [h.absent i j ne edge,panelMatrix,panelBits]⟩

theorem cubic_panel_sums {C : Fin 10→Fin 10→Bool} (c : CubicPanel C ∨ ∀ s t,C s t=false) :
    ∃ d : ℝ,d≤3 ∧ (∀ s,(∑ t,panelMatrix C s t)=d) ∧ ∀ t,(∑ s,panelMatrix C s t)=d := by
  rcases c with ok|zero
  · refine ⟨3,le_rfl,fun s=>?_,fun t=>?_⟩
    · change (∑ t,(panelBits C s t:ℝ))=3;exact_mod_cast ok.1 s
    · change (∑ s,(panelBits C s t:ℝ))=3;exact_mod_cast ok.2.1 t
  · exact ⟨0,by norm_num,fun _=>by simp [panelMatrix,panelBits,zero],fun _=>by simp [panelMatrix,panelBits,zero]⟩
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.Completed.pull
#print axioms SparseHalfSuite.PetersenPieces.reindex_bill
#print axioms SparseHalfSuite.PetersenPieces.goodHands_reindex
#print axioms SparseHalfSuite.PetersenPieces.single_panel
#print axioms SparseHalfSuite.PetersenPieces.cubic_panel_sums
