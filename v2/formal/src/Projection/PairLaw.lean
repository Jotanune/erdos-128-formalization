import Projection.TwoPlaces

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Endpoints
def duo (a : V×V) (i : Fin 2) := if i=0 then a.1 else a.2

theorem duo_mean [Fintype V] (w : V→ℝ) (f : (Fin 2→V)→ℝ) :
    lawMean (iid w 2) f=lawMean (Flags.productLaw w w) (fun u=>f (duo u)) := by
  let e : (Fin 2→V)≃(V×V) :=
    ⟨fun x=>(x 0,x 1),duo,fun x=>by funext i; rcases show i=0 ∨ i=1 from by omega with rfl|rfl <;> rfl,fun _=>rfl⟩
  apply Fintype.sum_equiv e
  intro x
  change iid w 2 x*f x=w (x 0)*w (x 1)*f (duo (x 0,x 1))
  rw [show duo (x 0,x 1)=x from e.left_inv x]
  simp [iid,Fin.prod_univ_succ]

def observed (G : SimpleGraph V) (x : Fin 5→V) (u : V×V) : Endpoints :=
  ⟨draw G x u.1,draw G x u.2,decide (G.Adj u.1 u.2)⟩

theorem duo_spell (G : SimpleGraph V) (x : Fin 5→V) (u : V×V) :
    spell G x (duo u) = (observed G x u).code := by
  have he (fan inside : Matrix) :
      alphabet 5 2 fan inside =
      alphabet 5 1 (fun i _=>fan i 0) inside +
        32*alphabet 5 1 (fun i _=>fan i 1) inside +
        1024*(inside 0 1).toNat := by
    have hh (f : ℕ→ℕ) : accumulate 2 f=f 0+f 1 := by simp [accumulate]
    have hk (f : ℕ→ℕ) : accumulate 1 f=f 0 := by simp [accumulate]
    cases hs:inside 0 1 <;> simp [alphabet,hh,hk,hs,pairIndex]
  unfold spell
  rw [he]
  simp [observed,code,draw,spell,alphabet,duo,touches,adjacency,accumulate]

def renameRoots (d : ℕ) (x : Fin 5→V) (j : ℕ) := x ⟨(pos d j)%5,Nat.mod_lt _ (by decide)⟩
def reorderMask (d a : ℕ) := col (fun i _=>a.testBit ((pos d i)%5)) 0 5
def changeNames (d : ℕ) (p : Endpoints) : Endpoints :=
  ⟨reorderMask d p.x,reorderMask d p.y,p.e⟩

theorem reorderMask_lt (d a : ℕ) : reorderMask d a < 64 :=
  lt_of_lt_of_le (col_bound _ _ _) (by decide)

theorem named_draw (G : SimpleGraph V) (d : ℕ) (x : Fin 5→V) (u : V) :
    reorderMask d (draw G x u) = rootMask 5 G (renameRoots d x) u := by
  symm
  apply signature (by decide)
  intro j _
  exact (draw_bit G x u ⟨(pos d j)%5,Nat.mod_lt _ (by decide)⟩).symm

theorem named_obs (G : SimpleGraph V) (d : ℕ) (x : Fin 5→V) (u : V×V) :
    changeNames d (decode (tagC (spell G x (duo u))))=changeNames d (observed G x u) ∨
    changeNames d (decode (tagC (spell G x (duo u))))=(changeNames d (observed G x u)).swap := by
  rw [duo_spell]
  rcases sorted (z:=observed G x u) (draw_lt G x u.1) (draw_lt G x u.2) with h|h
  · left;rw [h]
  · right;rw [h];rfl

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.duo_mean
#print axioms L128.Bound23.Price.Projection.duo_spell
#print axioms L128.Bound23.Price.Projection.reorderMask_lt
#print axioms L128.Bound23.Price.Projection.named_draw
#print axioms L128.Bound23.Price.Projection.named_obs
