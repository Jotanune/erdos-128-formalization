import PetersenCurve.Quotient

/- Quotienting capacities and occupations on the ten labels preserves
   the cost with the same undirected-edge convention. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {π : V → Name} {f : V → ℝ}

theorem push_test (π : V → Name) (f : V → ℝ) (g : Name → ℝ) :
    ∑ a,push f π a*g a=∑ i,f i*g (π i) := by
  simp only [push,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

theorem push_total (π : V → Name) (f : V → ℝ) : ∑ a,push f π a=∑ i,f i := by
  simpa only [mul_one] using push_test π f (fun _=>1)

theorem push_bounds (π : V → Name) (hf : ∀ i,0≤f i ∧ f i≤w i) (a : Name) :
    0≤push f π a ∧ push f π a≤push w π a := by
  constructor
  · apply sum_nonneg
    intro i _
    split_ifs
    · exact (hf i).1
    exact le_rfl
  apply sum_le_sum
  intro i _
  split_ifs
  · exact (hf i).2
  exact le_rfl

theorem push_half (π : V → Name) (hf : PhysicalHalf w f) : PhysicalHalf (push w π) (push f π) :=
  ⟨push_bounds π hf.1,(push_total _ _).trans hf.2⟩

theorem push_energy (hc : ∀ i j,0<w i → 0<w j → (G.Adj i j ↔ petersen.Adj (π i) (π j)))
    (hf : ∀ i, 0≤f i ∧ f i≤w i) : energy G f=energy petersen (push f π) := by
  have E : 2*energy G f=2*energy petersen (push f π) := by
    rw [←weighted_degree_average,←weighted_degree_average,push_test]
    apply on_supp (fun i=>(hf i).1)
    intro i hi
    rw [←hit_mass,←hit_mass,push_test]
    apply on_supp (fun i=>(hf i).1)
    intro j hj
    simp only [hit,hc i j (hi.trans_le (hf i).2) (hj.trans_le (hf j).2)]
  linarith only [E]

theorem push_restrict (w : V → ℝ) (π : V → Name) (S : Set Name) :
    push (restricted w (π ⁻¹' S)) π = restricted (push w π) S := by
  funext a
  unfold push restricted
  simp only [Set.mem_preimage]
  by_cases h : a∈S
  · rw [if_pos h]
    apply sum_congr rfl
    intro i _
    by_cases e : π i=a <;> simp [e,h]
  rw [if_neg h]
  apply sum_eq_zero
  intro i _
  by_cases e : π i=a <;> simp [e,h]

theorem push_cut (hc : ∀ i j,0<w i → 0<w j → (G.Adj i j ↔ petersen.Adj (π i) (π j)))
    (hw : Normalized w) (S : Set Name) :
    cut G w ≤ cutInternalEnergy petersen (push w π) S := by
  have hr (U : Set V) (i : V) : 0≤restricted w U i ∧ restricted w U i≤w i := by
    unfold restricted
    split_ifs <;> simp [hw.1 i]
  refine (cut_le G w (π ⁻¹' S)).trans_eq ?_
  unfold cutInternalEnergy
  rw [push_energy hc (hr _),push_energy hc (hr _),push_restrict]
  rw [show (π ⁻¹' S)ᶜ=π ⁻¹' Sᶜ from rfl,push_restrict]

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.push_energy
#print axioms L128.PetersenCurve.push_cut

