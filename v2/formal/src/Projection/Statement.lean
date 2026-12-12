import Projection.Exposure

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


variable {r m : ℕ} {u : Context r m} {b : Family} {ds : List ℕ}
    {a : Atlas} {s : Array Rotation}

def bill (a : Atlas) (n i : ℕ) (u : Context r m) (q : Fee) :=
  ∑ j : Fin n,amount u q (a.atom (a.pin i j.val))

theorem billed (hc : u.Valid) (hd : design r m m ds=true) (hs : rotations r m s=true)
    (hp : Confirmed u b ds a s 0 b.size) (q : Fee) {i : ℕ} (hi : i<b.size)
    {x : Fin (r+(m+m))→V} (hx : Fits G x (graph b i)) :
    bill a ds.length i u q=sym (invoice r m u.T u.dec G q) x := by
  obtain ⟨rep,e,hr,he⟩:=design_equiv hd
  unfold sym bill
  rw [←e.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨_,h,ht,hq⟩:=hp i (Nat.zero_le _) hi _ j.isLt
  have hh:=probe_fee (p:=a.atom (a.pin i j.val)) hc q hx (rep j) (hr j) (each_iff.mp hs _ ht)
  rw [List.getElem?_eq_getElem j.isLt,Option.getD_some] at hq
  rw [hh hq]
  simp only [grouped,he,Equiv.trans_apply]

theorem proved_bill [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    (c : Complete.{u} (r+(m+m)) b) (hc : u.Valid) (hd : design r m m ds=true)
    (hs : rotations r m s=true) (hp : Confirmed u b ds a s 0 b.size) {q : Fee}
    (h : Safe r m u.T G w q) :
    0 ≤ expect tf w c (fun i=>bill a ds.length i u q) := by
  rw [sym_expect tf c w _ (invoice r m u.T u.dec G q)
    (fun _ hi _ hx=>billed hc hd hs hp q hi hx)]
  exact mul_nonneg (by positivity) (safe_invoice hw h u.dec)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.billed
#print axioms L128.Bound23.Price.Projection.proved_bill
