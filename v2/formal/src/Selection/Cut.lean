import Selection.Laws
import Universal.Filling

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {A B : V → ℝ} {a r : ℝ}

/-- The two weights need only add to the capacity. The first is independent. -/
structure Split (G : SimpleGraph V) (H A B : V → ℝ) (a r : ℝ) : Prop where
  left : ∀ v, 0 ≤ A v
  right : ∀ v, 0 ≤ B v
  join : ∀ v, A v + B v = H v
  massA : ∑ v,A v = a
  massB : ∑ v,B v = r
  indep : energy G A = 0

def side (G : SimpleGraph V) (H : V → ℝ) (v : V) :=
  restricted H (neighborSites G v)

def outside (G : SimpleGraph V) (H : V → ℝ) (v x : V) := H x - side G H v x

theorem neigh_split (tf : TriangleFree G) (hn : ∀ v,0 ≤ H v) (hm : ∑ v,H v=M) (v : V) :
    Split G H (side G H v) (outside G H v) (weightedDegree G H v) (M-weightedDegree G H v) := by
  refine ⟨?_,?_,?_,rfl,?_,energy_restricted_independent G H _ (neighborhood_independent G tf v)⟩
  · intro x
    unfold side restricted
    split_ifs
    · exact hn x
    · exact le_rfl
  · intro x
    unfold outside side restricted
    split_ifs
    · simp
    · simpa only [sub_zero] using hn x
  · intro x
    unfold outside
    ring
  · unfold outside
    rw [sum_sub_distrib,hm]
    rfl

theorem Split.masses (h : Split G H A B a r) : 0 ≤ a ∧ 0 ≤ r := by
  rw [←h.massA,←h.massB]
  exact ⟨sum_nonneg fun v _=>h.left v,sum_nonneg fun v _=>h.right v⟩

theorem Split.portion (h : Split G H A B a r) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) {c : ℝ}
    (hc : x*a+y*r=c) :
    PhysicalPortion H c (fun v=>x*A v+y*B v) := by
  constructor
  · intro v
    exact ⟨add_nonneg (mul_nonneg hx (h.left v)) (mul_nonneg hy (h.right v)),
      (add_le_add (mul_le_of_le_one_left (h.left v) hx')
        (mul_le_of_le_one_left (h.right v) hy')).trans (h.join v).le⟩
  · rw [sum_add_distrib,←mul_sum,←mul_sum,h.massA,h.massB,hc]

theorem Split.cost (h : Split G H A B a r) (x y : ℝ) :
    energy G (fun v=>x*A v+y*B v) =
      x*y*interaction G A B+y^2*energy G B := by
  rw [energy_affine,energy_scale,h.indep,interaction_symm,interaction_scale,interaction_symm]
  ring

theorem Split.total (h : Split G H A B a r) :
    energy G H = interaction G A B+energy G B := by
  simpa only [one_mul,h.join,one_pow] using h.cost 1 1

theorem Split.upper (h : Split G H A B a r) {D : ℝ} (hd : ∀ v,weightedDegree G H v ≤ D) :
    energy G H+energy G B ≤ r*D := by
  have hi : interaction G H B ≤ r*D := by
    rw [interaction_eq_degree_sum,←h.massB,sum_mul]
    exact sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (hd v) (h.right v)
  have he := interaction_shift G B A B 1
  simp only [one_mul,h.join,interaction_self] at he
  rw [interaction_symm G B H,interaction_symm G B A] at he
  linarith only [hi,he,h.total]

theorem Split.cross (h : Split G H A B a r) :
    interaction G A B = ∑ v,A v*weightedDegree G H v := by
  have he := interaction_shift G A A B 1
  simp only [one_mul,h.join,interaction_self,h.indep,mul_zero,zero_add] at he
  rw [←he,interaction_symm,interaction_eq_degree_sum]

theorem degree_range (G : SimpleGraph V) (hn : ∀ v,0 ≤ H v) (hm : ∑ v,H v=M) (v : V) :
    0 ≤ weightedDegree G H v ∧ weightedDegree G H v ≤ M := by
  constructor
  · apply sum_nonneg
    intro w _
    split_ifs
    · exact hn w
    · exact le_rfl
  · apply le_trans _ hm.le
    apply sum_le_sum
    intro w _
    split_ifs
    · exact le_rfl
    · exact hn w

end
end L128.Selection
#print axioms L128.Selection.neigh_split
#print axioms L128.Selection.Split.masses
#print axioms L128.Selection.Split.portion
#print axioms L128.Selection.Split.cost
#print axioms L128.Selection.Split.total
#print axioms L128.Selection.Split.upper
#print axioms L128.Selection.Split.cross
#print axioms L128.Selection.degree_range
