import Rigidity_VegaPublished
import Rigidity_ThirdCompletion
import Rigidity_OccurrenceClass
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

/-- A finite classified target with its published integer regulator. The
ordinary sparse-half input concerns only the three-colour core of the target. -/
structure VegaData (g : WindowGraph) (K : Type) [Fintype K] [DecidableEq K] where
  core : M K
  zone : K→Fin 3
  φ : g.Sites→Vega.Sites K
  lowerOrder : ℕ
  k : ℝ
  Ω : V (Vega.Sites K)
  symmetry : symm core
  bounds : ∀ i j,core i j∈Set.Icc 0 1
  zones : ∀ i j,zone i=zone j → core i j=0
  template : ∀ i j,matrixOf g.rel i j=Vega.matrix core zone (φ i) (φ j)
  order : 2≤lowerOrder
  top : k≤9*(lowerOrder:ℝ)-6
  nn : ∀ i,0≤Ω i
  total : ∑ i,Ω i=3*k-1
  flat : ∀ i,row (Vega.matrix core zone) Ω (φ i)=k
  live : ∀ j,0<Ω j → ∃ i,φ i=j
  outer : ∀ i∈Vega.sixSites K,3*(lowerOrder:ℝ)-4≤Ω i
  apex : 0<Ω (.inr (.inr (.inr 0)))
  halves : Vega.OrdinaryCore core

theorem VegaData.physical_bound {g : WindowGraph} {K : Type} [Fintype K] [DecidableEq K] (D : VegaData g K)
    (w : V g.Sites) (hw : capacities w) {ε : ℝ} (en : 0≤ε) (tiny : ε≤1/1000000)
    (lo : ∀ i,1/3-ε≤row (matrixOf g.rel) w i) (hi : ∀ i,row (matrixOf g.rel) w i≤1/3+ε) :
    beta (matrixOf g.rel) w≤14752701683/750498000000 := by
  let q:=push D.φ w
  let H:=Vega.matrix D.core D.zone
  let u (i : K):=q (.inl i)
  let p (i : Fin 3):=q (.inr (.inl i))
  let r (i : Fin 3):=q (.inr (.inr (.inl i)))
  let x:=q (.inr (.inr (.inr 0)))
  let y:=q (.inr (.inr (.inr 1)))
  have eq : Vega.profile u p r x y=q := by
    funext j;rcases j with i|i
    · rfl
    rcases i with i|i
    · rfl
    rcases i with i|i
    · rfl
    fin_cases i <;> rfl
  have adj : matrixOf g.rel=fun i j=>H (D.φ i) (D.φ j):=by funext i j;exact D.template i j
  have degree (i : g.Sites) : row H q (D.φ i)=row (matrixOf g.rel) w i:=by
    rw [adj];simpa only [row,mul_comm] using push_test D.φ w (H (D.φ i))
  have inImage (j : Vega.Sites K) (hj : 0<q j) : ∃ i,D.φ i=j:=by
    by_contra! no
    have z : q j=0:=by simp [q,push,no]
    exact hj.ne' z
  have bound:=Vega.published_vega D.core D.zone D.symmetry D.bounds D.zones u p r x y ε
    (eq ▸ push_capacity D.φ hw) en tiny D.lowerOrder D.order D.k D.top D.Ω D.nn D.total
    (by rw [eq];intro j h;obtain ⟨i,rfl⟩:=inImage j h;exact D.flat i) D.outer D.apex
    (by rw [eq];intro j h;obtain ⟨i,rfl⟩:=D.live j h;exact (lo i).trans_eq (degree i).symm)
    (by rw [eq];intro j h;obtain ⟨i,rfl⟩:=D.live j h;exact (degree i).trans_le (hi i)) D.halves
  rw [eq] at bound
  exact (hom_bound D.φ (fun i j=>(D.template i j).le) hw).trans bound

def TargetClassification : Prop := ∀ g : WindowGraph,
  (∀ i j,i≠j → ¬g.rel i j → ∃ k,g.rel i k ∧ g.rel j k) → FourOccurrenceProperty g.rel →
    (∃ c : g.Sites→Fin 3,∀ i j,c i=c j → ¬g.rel i j) ∨
    ∃ (K : Type) (fin : Fintype K) (dec : DecidableEq K), Nonempty (@VegaData g K fin dec)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.VegaData.physical_bound
