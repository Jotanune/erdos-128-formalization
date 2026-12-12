import Projection.Grouping
import Price.Dispatch

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


variable {r s t : ℕ} {ds : List ℕ}

/-- A transversal for the product of three symmetric groups. All positions are
distinguished even when the vertices sampled there happen to be equal. -/
theorem slot_key {d : ℕ} {σ : Sym (r+(s+t))} (h : testsPerm (r+(s+t)) d=true)
    (hs : ∀ i,(σ i).val = pos d i.val) (z : Three r s t) :
    slotCode r s t d =
      ∑ i : Fin (r+(s+t)),zone r s (((blocks z).trans σ).symm i).val*3^i.val := by
  simp only [testsPerm,each_iff,Bool.and_eq_true,beq_iff_eq] at h
  rw [slotCode,accumulate_eq]
  apply Finset.sum_congr rfl
  intro i _
  let k := ((blocks z).trans σ).symm i
  have he : pos d (blocks z k).val=i.val := by
    rw [←hs]
    exact congrArg Fin.val (((blocks z).trans σ).apply_symm_apply i)
  have hr := (h _ (blocks z k).isLt).2
  rw [he] at hr
  rw [hr,stable]

theorem design_equiv (h : design r s t ds=true) :
    ∃ (rep : Fin ds.length → Sym (r+(s+t)))
      (e : Fin ds.length × Three r s t ≃ Sym (r+(s+t))),
      (∀ i k,(rep i k).val=pos (ds.get i) k.val) ∧
      ∀ i z,e (i,z)=(blocks z).trans (rep i) := by
  simp only [design,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hp := List.pairwise_iff_get.mp (ordered_codes h.2).2
  have ht (i : Fin ds.length) := h.1.2 _ (ds.get_mem i)
  choose rep hr using fun i=>testsPerm_sound (ht i)
  let f (z : Fin ds.length × Three r s t) := (blocks z.2).trans (rep z.1)
  have hi : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change (blocks u).trans (rep i) = (blocks v).trans (rep j) at he
    have hh : slotCode r s t (ds.get i)=slotCode r s t (ds.get j) := by
      rw [slot_key (ht i) (hr i) u,slot_key (ht j) (hr j) v,he]
    have heq : i=j := by
      rcases lt_trichotomy i j with hl|hl|hl
      · exact ((hp i j hl).ne hh).elim
      · exact hl
      · exact ((hp j i hl).ne hh.symm).elim
    subst j
    have huv : blocks u=blocks v := by
      apply Equiv.ext
      intro k
      exact (rep i).injective (congrArg (fun σ=>σ k) he)
    rw [blocks_injective huv]
  have hc : Fintype.card (Fin ds.length × Three r s t)=Fintype.card (Sym (r+(s+t))) := by
    simp only [Three,Sym,Fintype.card_prod,Fintype.card_fin,Fintype.card_perm,h.1.1]
  exact ⟨rep,Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,hc⟩),hr,fun _ _=>rfl⟩

def sym {n : ℕ} (f : (Fin n → V) → ℝ) (x : Fin n→V) :=
  ∑ σ : Sym n,f (fun i=>x (σ i))

def grouped (r s t : ℕ) (f : (Fin (r+(s+t)) → V) → ℝ) (x : Fin (r+(s+t))→V) :=
  ∑ z : Three r s t,f (fun i=>x (blocks z i))

theorem grouped_sum (h : design r s t ds=true) (f : (Fin (r+(s+t)) → V) → ℝ)
    (x : Fin (r+(s+t))→V) (F : ℕ→ℝ)
    (hf : ∀ d ∈ ds,∀ σ : Sym (r+(s+t)),(∀ i,(σ i).val=pos d i.val) →
        F d=grouped r s t f (fun i=>x (σ i))) :
    (ds.map F).sum=sym f x := by
  obtain ⟨rep,e,hr,he⟩:=design_equiv h
  unfold sym
  rw [←e.sum_comp,Fintype.sum_prod_type,Price.map_sum_get]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf _ (ds.get_mem i) (rep i) (hr i)]
  simp only [grouped,he,Equiv.trans_apply]

theorem sym_permute {n : ℕ} (f : (Fin n → V) → ℝ) (x : Fin n→V) (σ : Sym n) :
    sym f (fun i=>x (σ i))=sym f x := by
  unfold sym
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro k
  rfl

theorem sym_mean {n : ℕ} [Fintype V] (w : V→ℝ) (f : (Fin n → V) → ℝ) :
    lawMean (iid w n) (sym f) = (n.factorial:ℝ)*lawMean (iid w n) f := by
  unfold sym
  rw [avg_sum]
  simp only [exchange,Finset.sum_const,Finset.card_univ,Sym,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul]

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.slot_key
#print axioms L128.Bound23.Price.Projection.design_equiv
#print axioms L128.Bound23.Price.Projection.grouped_sum
#print axioms L128.Bound23.Price.Projection.sym_permute
#print axioms L128.Bound23.Price.Projection.sym_mean
