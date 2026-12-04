import Rigidity_SupportTests
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

def Admissible (S : Finset (Fin 20)) (w : V (Fin 20)) : Prop :=
  capacities w ∧ (∀ i,i∈S ↔ 0<w i) ∧ ∀ i∈S,1/3≤row (massMatrix graph) w i

def OrbitBound (m : ℕ) (b : ℝ) : Prop :=
  ∀ w,Admissible (active m) w → beta (massMatrix graph) w≤b

def ValidMap (s t : ℕ) (f g : Fin 20→Fin 20) : Prop :=
  (∀ i,g (f i)=i) ∧ (∀ i,f (g i)=i) ∧ (∀ i j,graph (f i) (f j)=graph i j) ∧
  ∀ i,i∈active s ↔ f i∈active t
instance (s t : ℕ) (f g : Fin 20→Fin 20) : Decidable (ValidMap s t f g) := by
  unfold ValidMap;infer_instance

theorem orbit_transfer {s t : ℕ} {f g : Fin 20→Fin 20} (cert : ValidMap s t f g) {b : ℝ}
    (known : OrbitBound s b) : OrbitBound t b := by
  intro w law
  let e : Fin 20≃Fin 20:=⟨f,g,cert.1,cert.2.1⟩
  let A:=massMatrix graph
  have adj (i j : Fin 20) : A (e i) (e j)=A i j := by
    change (if graph (f i) (f j) then (1:ℝ) else 0)=_;rw [cert.2.2.1]
    rfl
  have wlaw : capacities (w∘e) := ⟨fun i=>law.1.1 _,(e.sum_comp w).trans law.1.2⟩
  have support i : i∈active s ↔ 0<(w∘e) i := (cert.2.2.2 i).trans (law.2.1 _)
  have field i : row A (w∘e) i=row A w (e i) := by
    have bill:=e.sum_comp (fun j=>A (e i) j*w j)
    simp only [adj] at bill;exact bill
  have lower i (hi : i∈active s) : 1/3≤row A (w∘e) i := (field i).symm ▸ law.2.2 _ ((cert.2.2.2 i).mp hi)
  have bound:=known (w∘e) ⟨wlaw,support,lower⟩
  have paid:=Cuts.relabel_beta e A law.1
  have eq : (fun i j=>A (e i) (e j))=A := by funext i j;exact adj i j
  rw [eq] at paid;exact paid ▸ bound

end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.orbit_transfer
