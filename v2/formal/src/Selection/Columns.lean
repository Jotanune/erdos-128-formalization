import Selection.Input
import Erdos128.BCLWeightedTransfer

namespace L128.Selection
open Erdos128 L128.Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
def assignments (G : SimpleGraph V) (j : ℕ) : Set (Fin j→V→ℝ) :=
  Set.Icc 0 1 ∩ {F | (∀ r,∑ x,F r x=1/(j:ℝ)) ∧
    (∑ r,energy G (F r))≤1/(4*(j:ℝ)^2)}

def collapse {j : ℕ} (F : Fin j→V→ℝ) (x : V) := ∑ r,F r x

def balanced (G : SimpleGraph V) (j : ℕ) : Set (V→ℝ) := collapse '' assignments G j

theorem divisible_clones (k : V→ℕ) (hk : 0<multiplicityMass k)
    (n j : ℕ) (hj : 0<j) :
    ∃ l : V→ℕ, multiplicityWeights l=multiplicityWeights k ∧
      n≤Fintype.card (CloneVertices l) ∧ j ∣ Fintype.card (CloneVertices l) ∧
      0<Fintype.card (CloneVertices l) := by
  let r:=j*(n+1)
  have hr : 0<r:=Nat.mul_pos hj (Nat.succ_pos _)
  refine ⟨fun v=>r*k v,multiplicityWeights_scale k hr,?_⟩
  rw [cloneVertices_card,multiplicityMass_scale]
  refine ⟨?_,?_,Nat.mul_pos hr hk⟩
  · have h : n+1≤r:=by unfold r; nlinarith
    nlinarith
  · exact ⟨(n+1)*multiplicityMass k,Nat.mul_assoc ..⟩

theorem rational_columns (bcl : Partitions.{u}) (tf : TriangleFree G)
    {j : ℕ} (hj : j=2 ∨ j=3) (k : V→ℕ) (hk : 0<multiplicityMass k) :
    multiplicityWeights k∈balanced G j := by
  obtain ⟨n,cut⟩:=bcl j hj
  obtain ⟨l,same,large,divides,live⟩:=divisible_clones k hk n j (by omega)
  let N:=Fintype.card (CloneVertices l)
  let φ (x : CloneVertices l) := x.1
  let A:=twinGraph G φ
  have npos : (0:ℝ)<N:=by exact_mod_cast live
  obtain ⟨χ,mass,pay⟩:=cut _ A (twinGraph_triangleFree _ _ tf) large divides
  let pick (r : Fin j) (x : CloneVertices l) : ℝ:=if χ x=r then 1 else 0
  let layer (r : Fin j) (x : CloneVertices l):=(1/(N:ℝ))*pick r x
  let F (r : Fin j):=foldWeights φ (layer r)
  have fn (r x) : 0≤F r x := by
    apply sum_nonneg
    intro y _
    simp only [layer,pick]
    split_ifs <;> positivity
  have eq (r) : (∑ x,F r x)=1/(j:ℝ):=by
    have d:=foldWeights_sum φ (layer r) (fun _=>1)
    simp only [mul_one] at d
    unfold F
    rw [d]
    unfold layer pick
    rw [←mul_sum,mass]
    change 1/(N:ℝ)*(N/j)=_
    field_simp
  have fu (r x) : F r x≤1:=by
    have d:=(single_le_sum (f:=F r) (fun i _=>fn r i) (mem_univ x)).trans_eq (eq r)
    exact d.trans (by rcases hj with rfl|rfl <;> norm_num)
  refine ⟨F,⟨⟨fn,fu⟩,eq,?_⟩,?_⟩
  · have h (r) : energy G (F r)=(1/(N:ℝ))^2*energy A (pick r) := by
      unfold F
      rw [energy_foldWeights]
      exact energy_scale A (pick r) _
    simp_rw [h]
    rw [←mul_sum]
    change (∑ r,energy A (pick r))≤(N:ℝ)^2/(4*(j:ℝ)^2) at pay
    apply (mul_le_mul_of_nonneg_left pay (sq_nonneg _)).trans
    apply le_of_eq
    field_simp
  · rw [←same]
    have coeff (x : CloneVertices l) : ∑ r,layer r x=1/(N:ℝ):=by
      simp [layer,pick]
    have folded : collapse F=foldWeights φ (fun _=>1/(N:ℝ)):=by
      funext v
      unfold collapse F foldWeights
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      by_cases eq : φ x=v <;> simp [eq,coeff]
    rw [folded]
    change foldWeights (fun z : CloneVertices l=>z.1) (fun _=>1/(N:ℝ))=_
    rw [fold_uniform_clones]
    unfold N
    rw [cloneVertices_card]
    rfl

end
end L128.Selection
#print axioms L128.Selection.divisible_clones
#print axioms L128.Selection.rational_columns
