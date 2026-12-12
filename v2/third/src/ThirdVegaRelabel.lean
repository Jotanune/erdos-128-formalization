import ThirdVegaLarge
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}


/-- Relabelling need preserve adjacency only between the live sites. -/
theorem relabel_bound (w : V (Site n)) (law : capacities w) (σ : Equiv.Perm (Site n))
    (ok : ∀ i j,0<w (σ i)→0<w (σ j)→graph n i j=graph n (σ i) (σ j)) :
    capacities (w ∘ σ) ∧
    (∀ i,0<w (σ i)→ row (graph n) (w ∘ σ) i=row (graph n) w (σ i)) ∧
    beta (graph n) w≤beta (graph n) (w ∘ σ) := by
  have law' : capacities (w ∘ σ):=⟨fun i=>law.1 _,(Equiv.sum_comp σ w).trans law.2⟩
  have transport (v : V (Site n)) (fit : ∀ i,v i ≠0 → 0<w (σ i))
      (i) (hi : 0<w (σ i)) : row (graph n) v i=row (graph n) (v ∘ σ.symm) (σ i) := by
    unfold row
    rw [←Equiv.sum_comp σ (fun j=>graph n (σ i) j * (v ∘ σ.symm) j)]
    apply sum_congr rfl
    intro j _
    by_cases zero : v j=0
    · simp [zero]
    · simp [ok i j hi (fit j zero)]
  refine ⟨law',?_,?_⟩
  · intro i hi
    have e:=transport (w ∘ σ) (fun j nz=>lt_of_le_of_ne (law.1 _) (Ne.symm nz)) i hi
    simpa [Function.comp_def] using e
  · obtain ⟨f,box,cost,_⟩:=optimum (graph n) law'
    have fit (i) (nz : f i≠0) : 0<w (σ i):=
      lt_of_lt_of_le (lt_of_le_of_ne (box.1 i).1 (Ne.symm nz)) (box.1 i).2
    have hf : f ∘ σ.symm ∈ halves w := by
      refine ⟨fun i=>?_,(Equiv.sum_comp σ.symm f).trans box.2⟩
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using box.1 (σ.symm i)
    apply (beta_le law hf).trans
    rw [←cost]
    unfold energy R4Rounding.cost form
    rw [←Equiv.sum_comp σ (fun i=>(f ∘ σ.symm) i * row (graph n) (f ∘ σ.symm) i)]
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases zero : f i=0
    · simp [zero]
    · rw [transport f fit i (fit i zero)]
      simp

namespace Small
abbrev S := Site 0
abbrev r₀ : S := root 0
abbrev r₁ : S := .inl (red 1)
abbrev b₀ : S := .inl (blue 0)
abbrev b₁ : S := .inl (blue 1)
abbrev g : S := .inl (green 0)
abbrev x : S:=X 0
abbrev y : S:=Y 0
abbrev p := pole 0
abbrev q := antipole 0

def adj (i j : S) : Bool :=
  match i,j with
  | .inl a,.inl b => cyclic 2 (position a) (position b)
  | .inl a,.inr (.inl h) | .inr (.inl h),.inl a |
    .inl a,.inr (.inr (.inl h)) | .inr (.inr (.inl h)),.inl a => decide (zone a=h)
  | .inr (.inl h),.inr (.inr (.inl l)) | .inr (.inr (.inl l)),.inr (.inl h) => decide (h≠l)
  | .inr (.inl _),.inr (.inr (.inr b)) | .inr (.inr (.inr b)),.inr (.inl _) => decide (b=0)
  | .inr (.inr (.inl _)),.inr (.inr (.inr b)) | .inr (.inr (.inr b)),.inr (.inr (.inl _)) => decide (b=1)
  | .inr (.inr (.inr b)),.inr (.inr (.inr c)) => decide (b≠c)
  | _,_ => false

theorem adjacency (i j : S) : graph 0 i j=if adj i j then 1 else 0 := by
  rcases i with i|i|i|i <;> rcases j with j|j|j|j <;>
    simp [graph,matrix,adj,base,andMatrix,Decidable.not_iff_not,
      ite_not] 

def Valid (f : S→S) (except : Finset S) : Prop :=
  (∀ i j,f i=f j→ i=j) ∧ ∀ i j, f i∉except → f j∉except → adj i j=adj (f i) (f j)
set_option synthInstance.maxSize 1024 in
set_option maxSynthPendingDepth 8 in
instance (f e) : Decidable (Valid f e) := by unfold Valid;infer_instance

variable {w : V S}
theorem rearrange (h : Weighted w) (f : S→S) {except : Finset S}
    (valid : Valid f except) (off : ∀ i∈except,w i=0)
    (live : ∀ i, i≠r₀ → i≠y → 0<w (f i)) :
    Weighted (w ∘ f) ∧ beta (graph 0) w≤beta (graph 0) (w ∘ f) := by
  let σ : Equiv.Perm S:=Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp (fun _ _=>valid.1 _ _))
  have ok (i j) (hi : 0<w (f i)) (hj : 0<w (f j)) :
      graph 0 i j=graph 0 (f i) (f j) := by
    have a : f i∉except:=fun hit=>hi.ne' (off _ hit)
    have b : f j∉except:=fun hit=>hj.ne' (off _ hit)
    rw [adjacency,adjacency,valid.2 _ _ a b]
  obtain ⟨law,eq,le⟩:=relabel_bound w h.law σ ok
  exact ⟨⟨law,live,fun i hi=>(h.low (f i) hi).trans_eq (eq i hi).symm⟩,le⟩
end Small

end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.relabel_bound
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.adjacency
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.rearrange
