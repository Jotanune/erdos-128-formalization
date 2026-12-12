import Even.Sample

namespace L128.Bound23.Even
open Erdos128 Host Flags
open scoped Classical

variable {V : Type*} {r k p : Nat} {d : Deck} {ds : List Nat}

def cost (r k : Nat) (d : Deck) (g i : Nat) : Nat :=
  observe r k d (edge g) (fun j => atPos i j.val)

def aggregate (ds : List Nat) (f : Nat → Nat) : Nat :=
  ds.foldl (fun u i => u + f i) 0

theorem aggregate_eq (ds : List Nat) (f : Nat → Nat) :
    aggregate ds f = (ds.map f).sum := by
  rw [List.sum_eq_foldl,List.foldl_map]
  rfl

theorem parsed {f : Nat → Nat} (h : ∀ i, small 2 (f i)) (hl : ds.length ≤ 40320) :
    small (2*ds.length) ((ds.map f).sum) ∧
    ∀ p < 14, (decoded ((ds.map f).sum) p ds.length:ℝ) =
      ∑ i : Fin ds.length, (decoded (f (ds.get i)) p 1:ℝ) := by
  induction ds with
  | nil =>
    constructor
    · intro p _
      simp [lane]
    · intro p _
      simp [decoded,lane]
  | cons i ds ih =>
    rw [List.length_cons] at hl
    have H := ih (by omega)
    have hlim : 2+2*ds.length ≤ 400000 := by omega
    constructor
    · rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact (add_small (h i) H.1 hlim).1
    · intro p hp
      refine Eq.trans ?_ (Fin.sum_univ_succ (n:=ds.length)
        (fun j => (decoded (f ((i::ds).get j)) p 1:ℝ))).symm
      rw [List.map_cons,List.sum_cons]
      have he := add_decoded (p:=1) (q:=ds.length) (h i) H.1 hlim hp
      rw [Nat.add_comm 1] at he
      simp only [List.length_cons,he,Int.cast_add,H.2 _ hp]
      rfl

theorem Deck.Valid.parsed (hd : d.Valid) (hl : ds.length ≤ 40320) (r k g : Nat) :
    small (2*ds.length) (aggregate ds (cost r k d g)) ∧
    ∀ p < 14, (decoded (aggregate ds (cost r k d g)) p ds.length:ℝ) =
      ∑ i : Fin ds.length, (decoded (cost r k d g (ds.get i)) p 1:ℝ) := by
  rw [aggregate_eq]
  exact Even.parsed (fun i => hd.observed_bound r k _ _) hl

variable {G : SimpleGraph V} {s : Set V} {b : Book}

theorem Deck.Valid.host_entry (hd : d.Valid) {g : Nat}
    (hc : complete (r+(k+k)) ds = true) (hl : ds.length ≤ 40320)
    {x : Fin (r+(k+k)) → V} (hx : Realizes G s x g) (hp : p < 14) :
    (decoded (aggregate ds (cost r k d g)) p ds.length:ℝ) =
      ∑ σ : Equiv.Perm (Fin (r+(k+k))),
        (decoded (observe r k d (indicator G) (fun i => x (σ i))) p 1:ℝ) := by
  obtain ⟨e,he⟩ := bijection hc
  rw [(hd.parsed hl r k g).2 _ hp]
  apply Fintype.sum_equiv e
  intro i
  have E : cost r k d g (ds.get i) =
      observe r k d (indicator G) (fun j => x (e i j)) := by
    refine observation_map _ _ ?_
    intro u v
    dsimp only
    rw [← he i u,← he i v]
    apply Bool.eq_iff_iff.mpr
    rw [indicator,decide_eq_true_eq]
    exact hx.2 _ _
  rw [E]

variable [Fintype V] {w : V → ℝ}
theorem Deck.Valid.transfer (hd : d.Valid)
    (hc : complete (r+(k+k)) ds = true) (hl : ds.length ≤ 40320)
    (c : Chart G s b (r+(k+k))) (hw : Normalized w) (hp : p < 14) :
    0 ≤ ∑ t ∈ Finset.range b.size, c.P w t *
      (decoded (aggregate ds (cost r k d (b.get t))) p ds.length:ℝ) := by
  let F (x : Fin (r+(k+k)) → V) : ℝ := decoded (observe r k d (indicator G) x) p 1
  let b₀ (t : Nat) : ℝ := decoded (aggregate ds (cost r k d (b.get t))) p ds.length
  have H := c.symmetrize w F b₀ (fun _ _ _ hx => hd.host_entry hc hl hx hp)
  exact H.symm ▸ mul_nonneg (Nat.cast_nonneg _) (hd.mean hw hp r k G)

end L128.Bound23.Even
#print axioms L128.Bound23.Even.Deck.Valid.transfer
