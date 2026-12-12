import Projection.Pieces
import Projection.Marginal

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


def pairIndex (n j k : ℕ) :=
  let u := min j k
  u*(2*n-1-u)/2 + (max j k-u-1)

def aligned (r : ℕ) (T : Book) (a : Matrix) (d v : ℕ) : Bool :=
  let q := T.get (link v)
  decide (link v<T.size) && testsPerm r v &&
  each r fun j=>each r fun k=>edge q j k==a (pos d (pos v j)) (pos d (pos v k))

variable {r d v : ℕ} {a : Matrix} {T : Book}
theorem resolve (h : aligned r T a d v=true) :
    link v<T.size ∧ ∃ σ : Sym r,
    (∀ i,(σ i).val = pos v i.val) ∧ ∀ i j : Fin r,
      edge (T.get (link v)) i.val j.val=a (pos d (σ i).val) (pos d (σ j).val) := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq,each_iff,decide_eq_true_eq] at h
  obtain ⟨σ,hσ⟩:=testsPerm_sound h.1.2
  exact ⟨h.1.1,σ,hσ,fun i j=>by rw [hσ,hσ]; exact h.2 i i.isLt j j.isLt⟩

theorem as_type {φ : ℕ→ℕ} (ht : ∀ i<T.size,φ (score r (edge (T.get i)))=i)
    (h : aligned r T a d v=true) : link v=asType r φ a d := by
  obtain ⟨hl,σ,_,hs⟩:=resolve h
  unfold asType
  rw [←invariant (a:=edge (T.get (link v))) (b:=fun i j=>a (pos d i) (pos d j)) σ hs]
  exact (ht _ hl).symm

def trace (r : ℕ) (v : ℕ→ℕ) (a : Matrix) (ds : List ℕ) : Deck :=
  ds.map fun d=>(link (v d),a (pos d r) (pos d (r+1)))

def inspect (r : ℕ) (T : Book) (b : Family) (ds : List ℕ)
    (v : ℕ→ℕ→ℕ) (x : ℕ→Deck) (l u : ℕ) : Bool :=
  each (u-l) fun j=>let i:=l+j; let a:=graph b i
                    ds.all (fun d=>aligned r T a d (v i d)) && trace r (v i) a ds==x i

def Witnessed (r : ℕ) (T : Book) (b : Family) (ds : List ℕ)
    (v : ℕ→ℕ→ℕ) (x : ℕ→Deck) (l u : ℕ) : Prop :=
  ∀ i,l≤i → i<u →
  (∀ d∈ds,aligned r T (graph b i) d (v i d)=true) ∧ trace r (v i) (graph b i) ds=x i

variable {b : Family} {ds : List ℕ} {p : ℕ→ℕ→ℕ} {x : ℕ→Deck} {l m u : ℕ}
theorem inspected (h : inspect r T b ds p x l u=true) : Witnessed r T b ds p x l u := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  simp only [Nat.add_sub_of_le hl,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at he
  exact he

theorem Witnessed.append (h : Witnessed r T b ds p x l m) (k : Witnessed r T b ds p x m u) :
    Witnessed r T b ds p x l u := by
  intro i hl hu
  rcases lt_or_ge i m with hg|hg
  · exact h i hl hg
  · exact k i hg hu

theorem Witnessed.valid (h : Witnessed r T b ds p x l u)
    {φ : ℕ→ℕ} (ht : ∀ i<T.size,φ (score r (edge (T.get i)))=i) :
    CoveredDeck x (fun i=>erase r φ ds (graph b i)) l u := by
  intro i hl hu
  obtain ⟨he,hx⟩:=h i hl hu
  rw [←hx]
  unfold trace erase
  apply List.map_congr_left
  intro d hd
  rw [as_type ht (he _ hd)]

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.resolve
#print axioms L128.Bound23.Price.Projection.as_type
#print axioms L128.Bound23.Price.Projection.inspected
#print axioms L128.Bound23.Price.Projection.Witnessed.append
#print axioms L128.Bound23.Price.Projection.Witnessed.valid
