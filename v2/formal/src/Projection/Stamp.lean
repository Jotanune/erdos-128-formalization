import Projection.Stabilizers

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Packet where
  h : ℕ
  a : ℕ
  b : ℕ
  cross : Bool

variable {r m : ℕ} {a : Fin r→V} {x y : Fin m→V}

def Flag (G : SimpleGraph V) (a : Fin r→V) (z : Fin m→V) (u : ℕ) :=
  (∀ i j,atomBit r u i.val j.val=true ↔ G.Adj (a i) (z j)) ∧
  Fits G z (localBit r m u)

structure Face (T : Book) (G : SimpleGraph V) (a : Fin r→V) (x y : Fin m→V)
    (p : Packet) : Prop where
  bounded : p.h<T.size
  type : Fits G a (edge (T.get p.h))
  left : Flag G a x p.a
  right : Flag G a y p.b
  bit : crossing G x y=p.cross

theorem spell_as {u d f : ℕ} {σ : Sym r} {τ : Sym m} (h : Flag G a x u)
    (hs : ∀ i,(σ i).val = atPos d i.val) (ht : ∀ i,(τ i).val = atPos f i.val) :
    spell G (fun i=>a (σ i)) (fun j=>x (τ j))=rearrange r m u (atPos d) (atPos f) := by
  have he (i : Fin r) (j : Fin m) : touches G (fun i=>a (σ i)) (fun j=>x (τ j)) i.val j.val =
      atomBit r u (atPos d i.val) (atPos f j.val) := by
    apply Bool.eq_iff_iff.mpr
    rw [←hs,←ht,h.1]
    simp [touches]
  have hw (i j : Fin m) : adjacency G (fun j=>x (τ j)) i.val j.val =
      localBit r m u (atPos f i.val) (atPos f j.val) := by
    apply Bool.eq_iff_iff.mpr
    rw [←ht,←ht,h.2,adjacency_fits]
  simp only [spell,rearrange,alphabet,accumulate_eq,he,hw]

theorem crossing_permute (G : SimpleGraph V) (x y : Fin m→V) (σ τ : Sym m) :
    crossing G (fun i=>x (σ i)) (fun i=>y (τ i))=crossing G x y := by
  by_cases h : m=1
  · subst m
    unfold crossing
    simp only [↓reduceDIte]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,Subsingleton.elim (σ (⟨0,by decide⟩ : Fin 1)) (⟨0,by decide⟩ : Fin 1),
      Subsingleton.elim (τ (⟨0,by decide⟩ : Fin 1)) (⟨0,by decide⟩ : Fin 1)]
  · simp [crossing,h]

def entryFee (r m : ℕ) (q : Fee) (p : Packet) (d f g : ℕ) :=
  q p.h (rearrange r m p.a (atPos d) (atPos f))
    (rearrange r m p.b (atPos d) (atPos g)) p.cross

theorem cost_as {u : Context r m} {p : Packet} {d f g : ℕ} {σ : Sym r} {τ π : Sym m}
    (hu : u.Valid) (h : Face u.T G a x y p) (q : Fee)
    (hs : ∀ i,(σ i).val = atPos d i.val) (ht : ∀ i,(τ i).val = atPos f i.val)
    (hp : ∀ i,(π i).val = atPos g i.val) :
    applyAt u.T u.dec G q (fun i=>a (σ i)) (fun j=>x (τ j)) (fun j=>y (π j)) =
    if Stabilizers.kept r (u.T.get p.h) d then entryFee r m q p d f g else 0 := by
  have hh : u.dec (score r (adjacency G (fun i=>a (σ i))))=p.h := by
    rw [both_fit (τ:=σ) (σ:=Equiv.refl _) (adjacency_fits _ _) h.type]
    exact hu.recovers _ h.bounded
  unfold applyAt entryFee
  simp only [hh,Stabilizers.stabilizer hs h.type,spell_as h.left hs ht,spell_as h.right hs hp,
    crossing_permute,h.bit]

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.spell_as
#print axioms L128.Bound23.Price.Projection.crossing_permute
#print axioms L128.Bound23.Price.Projection.cost_as
