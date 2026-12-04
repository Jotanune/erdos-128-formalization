import Rigidity_HexagonEdgeBudget
open Finset
namespace SparseHalfSuite.Graphon.ColourWalk
noncomputable section
variable {X : Type}
def arrives (A : X→X→Prop) : ℕ→X→Prop
  | 0,_=>True
  | n+1,y=>∃ x,arrives A n x ∧ A x y

def step : ℕ→Fin 3
  | 0=>0
  | n+1=>step n+1

theorem path_bill (A : X→X→Prop) (col : X→Fin 3) (F : X→ℝ) (r : Fin 3→ℝ)
    (arc : ∀ x y,A x y → col y=col x+1 ∧ F y+r (col x)≤F x) :
    ∀ n y,arrives A n y → ∃ x,col y=col x+step n ∧ F y+(∑ j∈range n,r (col x+step j))≤F x := by
  intro n;induction n with
  | zero=>intro y _;exact ⟨y,by simp [step],by simp⟩
  | succ n ih=>
    intro y h;obtain ⟨v,endAt,e⟩:=h;obtain ⟨x,g,bill⟩:=ih v endAt
    obtain ⟨sy,price⟩:=arc v y e
    refine ⟨x,by rw [sy,g,step,add_assoc],?_⟩
    rw [sum_range_succ,←g];linarith only [bill,price]

theorem six_period (r : Fin 3→ℝ) (s : Fin 3) : (∑ j∈range 6,r (s+step j))=2*(r 0+r 1+r 2) := by
  simp only [sum_range_succ,sum_range_zero]
  fin_cases s
  · change 0+r 0+r 1+r 2+r 0+r 1+r 2=2*(r 0+r 1+r 2);ring
  · change 0+r 1+r 2+r 0+r 1+r 2+r 0=2*(r 0+r 1+r 2);ring
  · change 0+r 2+r 0+r 1+r 2+r 0+r 1=2*(r 0+r 1+r 2);ring

theorem short_paths (A : X→X→Prop) (col : X→Fin 3) (F : X→ℝ) (b r : Fin 3→ℝ)
    (arc : ∀ x y,A x y → col y=col x+1 ∧ F y+r (col x)≤F x)
    (low : ∀ x,b (col x)≤F x) (upper : ∀ x,F x≤b (col x)+b (col x+1))
    (window : ∀ i,b i<2*(r 0+r 1+r 2)) : ∀ y,¬arrives A 6 y := by
  intro y hit;obtain ⟨x,colours,bill⟩:=path_bill A col F r arc 6 y hit
  have eq : col y=col x := by simpa only [show step 6=0 by decide,add_zero] using colours
  rw [six_period] at bill;have l:=low y;rw [eq] at l
  linarith only [l,bill,upper x,window (col x+1)]

def level (A : X→X→Prop) (v : X) : ℕ := by
  classical
  exact ((range 6).filter (fun n=>arrives A n v)).max' ⟨0,mem_filter.mpr ⟨by decide,True.intro⟩⟩

theorem level_facts (A : X→X→Prop) (v : X) : level A v<6 ∧ arrives A (level A v) v ∧
    ∀ n,n<6 → arrives A n v → n≤level A v := by
  classical
  let S:=(range 6).filter (fun n=>arrives A n v)
  have non : S.Nonempty:=⟨0,mem_filter.mpr ⟨by decide,True.intro⟩⟩
  have best : level A v∈S:=max'_mem S non
  have valid:=mem_filter.mp best
  exact ⟨mem_range.mp valid.1,valid.2,fun n h p=>le_max' S n (mem_filter.mpr ⟨mem_range.mpr h,p⟩)⟩

theorem level_arc {A : X→X→Prop} (short : ∀ v,¬arrives A 6 v) {x y : X} (edge : A x y) :
    level A x<level A y := by
  have pre:=level_facts A x
  have path : arrives A (level A x+1) y:=⟨x,pre.2.1,edge⟩
  have hi : level A x+1≠6:=fun eq=>short y (eq ▸ path)
  exact (level_facts A y).2.2 _ (by omega) path

theorem previous {A : X→X→Prop} (short : ∀ v,¬arrives A 6 v) (y : X) (n : ℕ)
    (h : level A y=n+1) : ∃ x,level A x=n ∧ A x y := by
  have path:=(level_facts A y).2.1;rw [h] at path
  obtain ⟨x,before,edge⟩:=path
  have small:=level_arc short edge
  have bound:=(level_facts A y).1
  have large:=(level_facts A x).2.2 n (by omega) before
  exact ⟨x,by omega,edge⟩
end
end SparseHalfSuite.Graphon.ColourWalk
#print axioms SparseHalfSuite.Graphon.ColourWalk.path_bill
#print axioms SparseHalfSuite.Graphon.ColourWalk.six_period
#print axioms SparseHalfSuite.Graphon.ColourWalk.short_paths
#print axioms SparseHalfSuite.Graphon.ColourWalk.level_facts
#print axioms SparseHalfSuite.Graphon.ColourWalk.level_arc
#print axioms SparseHalfSuite.Graphon.ColourWalk.previous

