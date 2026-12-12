import Projection.Stamp

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


variable {r m : ℕ}

def amount (u : Context r m) (q : Fee) (p : Packet) :=
  ((u.stab.all p.h).map fun d=>
   (u.free.map fun f=>(u.free.map fun g=>entryFee r m q p d f g).sum).sum).sum

theorem over_perms {r : ℕ} {ds : List ℕ} (h : Host.complete r ds=true)
    (F : ℕ→ℝ) (H : Sym r→ℝ) (eh : ∀ d,∀ σ : Sym r,(∀ i,(σ i).val = atPos d i.val)→F d=H σ) :
    (ds.map F).sum=∑ σ,H σ := by
  obtain ⟨e,he⟩:=Host.bijection h
  rw [Price.map_sum_get]
  exact Fintype.sum_equiv e _ _ fun i=>eh _ _ (he i)

theorem filtered {ds : List ℕ} (p : ℕ→Bool) (F : ℕ→ℝ) :
    ((ds.filter p).map F).sum=(ds.map fun i=>if p i then F i else 0).sum := by
  induction ds with
  | nil=>simp
  | cons i ds ih=>cases he:p i <;>simp [he,ih]

theorem lower_filter {ds : List ℕ} (p : ℕ→Bool) (F : ℕ→ℕ→ℕ→ℝ) (i : ℕ) :
    (if p i then (ds.map fun j=>(ds.map fun k=>F i j k).sum).sum else 0)=
      (ds.map fun j=>(ds.map fun k=>if p i then F i j k else 0).sum).sum := by
  cases h:p i <;> simp

theorem grouped_invoice {u : Context r m} {p : Packet} (hu : u.Valid) (q : Fee)
    {x : Fin (r+(m+m))→V}
    (h : Face u.T G (first (m+m) x) (foot false x) (foot true x) p) :
    grouped r m m (invoice r m u.T u.dec G q) x = amount u q p := by
  unfold amount grouped
  rw [hu.exact p.h (Nat.zero_le _) h.bounded,filtered,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  symm
  apply over_perms hu.root
  intro d σ hs
  rw [lower_filter _ (entryFee r m q p)]
  apply over_perms hu.free
  intro f τ ht
  apply over_perms hu.free
  intro g π hp
  rw [←cost_as hu h q hs ht hp]
  unfold invoice foot first last
  simp only [blocks,join_left,join_right,Bool.false_eq_true,↓reduceIte]

theorem grouped_fixed (f : (Fin (r+(m+m))→V)→ℝ) (x : Fin (r+(m+m))→V)
    (z : Three r m m) :
    grouped r m m f (fun i=>x (blocks z i))=grouped r m m f x := by
  unfold grouped
  apply Fintype.sum_equiv (Equiv.mulLeft z)
  intro w
  congr 1; funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp only [blocks,join_left];rfl
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k; simp only [blocks,join_right,join_left];rfl
    · intro k; simp only [blocks,join_right];rfl

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.over_perms
#print axioms L128.Bound23.Price.Projection.filtered
#print axioms L128.Bound23.Price.Projection.lower_filter
#print axioms L128.Bound23.Price.Projection.grouped_invoice
#print axioms L128.Bound23.Price.Projection.grouped_fixed
