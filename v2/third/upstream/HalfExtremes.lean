import Main_Core
open Finset R3Spectral
namespace SparseHalfSuite
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def move (f : V ι) (u v : ι) (t : ℝ) : V ι :=
  fun i => f i + t*(atom v i-atom u i)

theorem move_feasible {w f : V ι} (hf : f ∈ halves w) {u v : ι} (hne : u ≠ v)
    {t : ℝ} (ht : 0 ≤ t) (ha : t ≤ f u) (hb : t ≤ w v - f v) : move f u v t ∈ halves w := by
  classical
  refine ⟨fun i => ?_,?_⟩
  · by_cases hi : i=u
    · subst i; simp [move,atom,hne]; constructor <;> linarith [(hf.1 u).2]
    · by_cases hj : i=v
      · subst i; simp [move,atom,hne.symm]; constructor <;> linarith [(hf.1 v).1]
      · simpa [move,atom,hi,hj] using hf.1 i
  · simp [move, Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,atom,hf.2]

theorem move_energy {A : M ι} (hs : symm A) (diag : ∀ i, A i i=0)
    (f : V ι) (u v : ι) (t : ℝ) :
    energy A (move f u v t) = energy A f + t*(row A f v-row A f u) - t^2*A u v := by
  classical
  let d : V ι := fun i => 1*atom v i+(-1)*atom u i
  have eval (i j : ι) : form A (atom i) (atom j) = A i j := by
    simp [atom_row,row,atom,mul_ite]
  have ed : energy A d = -A u v := by
    have := R4Rounding.splitCost A hs (atom v) (atom u) 1 (-1)
    change energy A d = _ at this
    simpa [atom_cost A _ (diag _),show ∀ i, R4Rounding.cost A (atom i)=0 from
      fun i => atom_cost A i (diag i),eval,hs v u] using this
  have fd : form A f d = row A f v - row A f u := by
    rw [form_symm hs f d,show form A d f = _ from form_add_left A (atom v) (atom u) f 1 (-1)]
    simp [atom_row,sub_eq_add_neg]
  have h := R4Rounding.splitCost A hs f d 1 t
  change energy A (fun i => 1*f i+t*d i) = 1^2*energy A f+t^2*energy A d+1*t*form A f d at h
  rw [ed,fd] at h
  unfold move
  simp only [d,one_mul,one_pow,neg_one_mul,sub_eq_add_neg,mul_neg] at h ⊢
  linarith only [h]

theorem first_order_half {A : M ι} (hs : symm A) (diag : ∀ i,A i i=0)
    (h0 : ∀ i j,0 ≤ A i j) {w f : V ι} (hf : f ∈ halves w)
    (hm : ∀ g ∈ halves w, energy A f ≤ energy A g) {u v : ι}
    (huv : u≠v) (hu : 0<f u) (hv : f v<w v) : row A f u ≤ row A f v := by
  let t := min (f u) (w v-f v)
  have ht : 0<t := lt_min hu (sub_pos.mpr hv)
  have h := hm _ (move_feasible hf huv ht.le (min_le_left _ _) (min_le_right _ _))
  rw [move_energy hs diag] at h
  by_contra! hbad
  nlinarith only [h,mul_pos ht (sub_pos.mpr hbad),mul_nonneg (sq_nonneg t) (h0 u v)]

def partialSites (w f : V ι) : Finset ι := univ.filter (fun i => 0<f i ∧ f i<w i)

theorem extreme_optimum {A : M ι} (hs : symm A) (diag : ∀ i,A i i=0)
    (h0 : ∀ i j,0 ≤ A i j) {w : V ι} (hw : capacities w) :
    ∃ f ∈ halves w, energy A f = beta A w ∧ (partialSites w f).card ≤ 1 := by
  classical
  let P := fun n : ℕ => ∃ f ∈ halves w, energy A f = beta A w ∧ (partialSites w f).card = n
  obtain ⟨g,hg,eg,_⟩ := optimum A hw
  have hex : ∃ n, P n := ⟨_,g,hg,eg,rfl⟩
  obtain ⟨f,hf,ef,hn⟩ := Nat.find_spec hex
  refine ⟨f,hf,ef,?_⟩
  by_contra! hc
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hc
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  let t := min (f u) (w v-f v)
  have ht : 0<t := lt_min hu'.1 (sub_pos.mpr hv'.2)
  let k := move f u v t
  have hk : k ∈ halves w := move_feasible hf huv ht.le (min_le_left _ _) (min_le_right _ _)
  have opt : ∀ g ∈ halves w, energy A f ≤ energy A g := fun g hg => ef ▸ beta_le hw hg
  have rev := first_order_half hs diag h0 hf opt huv.symm hv'.1 hu'.2
  have ek : energy A k = beta A w := by
    apply le_antisymm _ (beta_le hw hk)
    rw [← ef,show energy A k = _ from move_energy hs diag f u v t]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr rev),
      mul_nonneg (sq_nonneg t) (h0 u v)]
  have sub : partialSites w k ⊆ partialSites w f := by
    intro i hi
    by_cases a : i=u
    · exact a ▸ hu
    by_cases b : i=v
    · exact b ▸ hv
    simpa [partialSites,k,move,atom,a,b] using hi
  have strict : partialSites w k ⊂ partialSites w f := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub,?_⟩
    intro eq
    by_cases side : f u ≤ w v-f v
    · have h := (Finset.mem_filter.mp (eq ▸ hu : u ∈ partialSites w k)).2.1
      simp [k,move,atom,huv,t,min_eq_left side] at h
    · have h := (Finset.mem_filter.mp (eq ▸ hv : v ∈ partialSites w k)).2.2
      simp [k,move,atom,huv.symm,t,min_eq_right (le_of_not_ge side)] at h
  have low := Finset.card_lt_card strict
  have minimal := Nat.find_min' hex (show P (partialSites w k).card from ⟨k,hk,ek,rfl⟩)
  omega
end
end SparseHalfSuite
#print axioms SparseHalfSuite.move_feasible
#print axioms SparseHalfSuite.move_energy
#print axioms SparseHalfSuite.first_order_half
#print axioms SparseHalfSuite.extreme_optimum
