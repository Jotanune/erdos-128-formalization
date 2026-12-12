import ThirdPacking
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction
variable {E : Rel₁₂} {p n m d : ℕ}


def Ordered (E : Rel₁₂) (p : ℕ) (r : V₁₂) : Prop :=
  ∀ j k, r<j → j<k → row p j.val = row p k.val → E r k → E r j

def pull (E : Rel₁₂) (σ : Equiv.Perm V₁₂) : Rel₁₂ := fun i j=>E (σ i) (σ j)

instance (E : Rel₁₂) [DecidableRel E] (σ : Equiv.Perm V₁₂) : DecidableRel (pull E σ) :=
  fun i j=>inferInstanceAs (Decidable (E (σ i) (σ j)))

theorem freely (r j k : V₁₂) (h : Prefix E p r.val)
    (rj : r<j) (jk : j<k) (eq : row p j.val=row p k.val) :
    Prefix (pull E (Equiv.swap j k)) p r.val := by
  intro i l
  rw [h i l]
  unfold pull
  by_cases ir : i.val<r.val
  · have ij : i<j := lt_trans (show i<r from ir) rj
    have ik := lt_trans ij jk
    rw [Equiv.swap_apply_of_ne_of_ne ij.ne ik.ne]
    have same : E i j ↔ E i k := by
      have ok := (h i j).symm.trans (eq.symm ▸ h i k :
        (row p j.val).testBit i = true ↔ i.val < r.val ∧ i<k ∧ E i k)
      simpa only [ir,ij,ik,true_and] using ok
    by_cases lj : l=j
    · rw [lj,Equiv.swap_apply_left,same]
    by_cases lk : l=k
    · rw [lk,Equiv.swap_apply_right,same]
    rw [Equiv.swap_apply_of_ne_of_ne lj lk]
  · simp [ir]

def price (E : Rel₁₂) [DecidableRel E] (r : V₁₂) (σ : Equiv.Perm V₁₂) : ℕ :=
  ∑ l : V₁₂, if E (σ r) (σ l) then l.val else 0

theorem cheaper [DecidableRel E] (σ : Equiv.Perm V₁₂) (r j k : V₁₂)
    (rj : r<j) (jk : j<k) (no : ¬ E (σ r) (σ j)) (yes : E (σ r) (σ k)) :
    price E r (σ*Equiv.swap j k) < price E r σ := by
  unfold price
  rw [←Equiv.sum_comp (Equiv.swap j k)
    (fun l : V₁₂=>if E ((σ * Equiv.swap j k) r) ((σ * Equiv.swap j k) l) then l.val else 0)]
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne rj.ne (lt_trans rj jk).ne,
    Equiv.swap_apply_self]
  refine sum_lt_sum (fun l _=>?_) ⟨k,mem_univ _,?_⟩
  · by_cases lj : l=j
    · simp [lj,no]
    by_cases lk : l=k
    · simp [lk,yes,jk.le]
    rw [Equiv.swap_apply_of_ne_of_ne lj lk]
  · simpa only [if_pos yes,Equiv.swap_apply_right] using (show j.val < k.val from jk)

/-- Relabel the as yet unconstrained vertices so that at the next row,
neighbours precede non-neighbours inside each old incidence class. -/
theorem order_next [DecidableRel E] (r : V₁₂) (h : Prefix E p r.val) :
    ∃ σ,Prefix (pull E σ) p r.val ∧ Ordered (pull E σ) p r := by
  classical
  let choices := univ.filter (fun σ : Equiv.Perm V₁₂=>Prefix (pull E σ) p r.val)
  have nonempty : choices.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨σ,c,minimal⟩ := exists_min_image choices (price E r) nonempty
  have yes := (mem_filter.mp c).2
  refine ⟨σ,yes,?_⟩
  intro j k rj jk eq hit
  by_contra miss
  have ok : σ*Equiv.swap j k ∈ choices :=
    mem_filter.mpr ⟨mem_univ _,freely r j k yes rj jk eq⟩
  exact (not_lt_of_ge (minimal _ ok)) (cheaper σ r j k rj jk miss hit)

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.freely
#print axioms SparseHalfSuite.Graphon.Third.Census.cheaper
#print axioms SparseHalfSuite.Graphon.Third.Census.order_next
