import Verify.Chart

/-! A list of codes is proved to enumerate the entire permutation group
by checking a strict score order, two inverse maps and the cardinality.
The resulting averaging formula works for any observable on iid samples,
including tuples with repeated vertices. -/
namespace L128.Host
open Erdos128 Flags Residual

def score (n d : Nat) := sumN n (fun i => atPos d i * 8^i)

def growing (n : Nat) : Nat → List Nat → Bool
  | _,[] => true
  | k,d::ds => decide (k ≤ score n d) && growing n (score n d+1) ds

def complete (n : Nat) (ds : List Nat) : Bool :=
  (ds.length == n.factorial) && ds.all (permutation n) && growing n 0 ds

def sumCode (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | d::ds => f d + sumCode f ds

theorem score_eq {n a b : Nat} (h : ∀ i < n, atPos a i = atPos b i) :
    score n a = score n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih fun i hi => h i (by omega)
    unfold score at *
    rw [sumN,sumN,he,h n (by omega)]

theorem ordered_codes {n k : Nat} {ds : List Nat} (h : growing n k ds = true) :
    (∀ d ∈ ds, k ≤ score n d) ∧ List.Pairwise (fun a b => score n a < score n b) ds := by
  induction ds generalizing k with
  | nil => simp
  | cons d ds ih =>
    rw [growing,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,ht⟩ := ih h.2
    rw [List.pairwise_cons]
    refine ⟨?_,fun a ha => hl a ha,ht⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact h.1.trans (Nat.le_of_lt (hl a ha))

theorem bijection {n : Nat} {ds : List Nat} (h : complete n ds = true) :
    ∃ e : Fin ds.length ≃ Equiv.Perm (Fin n),
      ∀ i k, (e i k).val = atPos (ds.get i) k.val := by
  rw [complete,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hp := List.pairwise_iff_get.mp (ordered_codes h.2).2
  choose f hf using fun i : Fin ds.length => perm_valid (h.1.2 _ (ds.get_mem i))
  have hinj : Function.Injective f := by
    intro i j he
    have hs : score n (ds.get i) = score n (ds.get j) := by
      apply score_eq
      intro k hk
      exact (hf i ⟨k,hk⟩).symm.trans (by rw [he]; exact hf j ⟨k,hk⟩)
    rcases lt_trichotomy i j with ht | ht | ht
    · exact False.elim ((hp i j ht).ne hs)
    · exact ht
    · exact False.elim ((hp j i ht).ne hs.symm)
  have hc : Fintype.card (Fin ds.length) = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_fin,Fintype.card_perm,Fintype.card_fin,h.1.1]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩),hf⟩

theorem sumCode_sum (f : Nat → Nat) (ds : List Nat) :
    (sumCode f ds : ℝ) = ∑ i : Fin ds.length, (f (ds.get i) : ℝ) := by
  induction ds with
  | nil => simp [sumCode]
  | cons d ds ih =>
    rw [sumCode,Nat.cast_add,ih]
    exact (Fin.sum_univ_succ (n := ds.length) (fun i => (f ((d::ds).get i) : ℝ))).symm

theorem sumCode_perm {n : Nat} {ds : List Nat} (h : complete n ds = true)
    (f : Nat → Nat) (F : Equiv.Perm (Fin n) → ℝ)
    (same : ∀ d ∈ ds, ∀ σ : Equiv.Perm (Fin n), (∀ i, (σ i).val = atPos d i.val) →
        (f d : ℝ) = F σ) :
    (sumCode f ds : ℝ) = ∑ σ, F σ := by
  obtain ⟨e,he⟩ := bijection h
  rw [sumCode_sum]
  exact Fintype.sum_equiv e _ _ fun i => same _ (ds.get_mem i) (e i) (he i)

variable {V : Type*} [Fintype V] {n : Nat} {b : Book} {G : SimpleGraph V} {S : Set V}

theorem Chart.symmetrize (c : Chart G S b n) (w : V → ℝ) (F : (Fin n → V) → ℝ)
    (f : Nat → ℝ) (he : ∀ i < b.size, ∀ x : Fin n → V,
      Realizes G S x (b.get i) → f i = ∑ σ : Equiv.Perm (Fin n), F (fun j => x (σ j))) :
    ∑ i ∈ Finset.range b.size, c.P w i * f i =
      (n.factorial : ℝ) * lawMean (iid w n) F := by
  have hi (x : Fin n → V) :
      f (c.idx x) = ∑ σ : Equiv.Perm (Fin n), F (fun j => x (σ j)) := by
    rw [he _ (c.bound x) _ (c.exactGraph x)]
    exact Equiv.sum_comp (Equiv.mulLeft (c.perm x))
      (fun σ : Equiv.Perm (Fin n) => F (fun j => x (σ j)))
  rw [c.average]
  simp only [hi,avg_sum,exchange w F,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem Chart.transfer {ds : List Nat} (h : complete n ds = true)
    (c : Chart G S b n) (w : V → ℝ) (F : (Fin n → V) → ℝ)
    (f : Nat → Nat → Nat)
    (he : ∀ g, ∀ x : Fin n → V, Realizes G S x g → ∀ d ∈ ds, ∀ σ : Equiv.Perm (Fin n),
      (∀ i, (σ i).val = atPos d i.val) → (f g d : ℝ) = F (fun j => x (σ j))) :
    ∑ i ∈ Finset.range b.size, c.P w i * (sumCode (f (b.get i)) ds : ℝ) =
      (n.factorial : ℝ) * lawMean (iid w n) F :=
  c.symmetrize w F _ (fun i _ x hx => sumCode_perm h _ _ (he (b.get i) x hx))

end L128.Host
#print axioms L128.Host.bijection
#print axioms L128.Host.Chart.transfer
