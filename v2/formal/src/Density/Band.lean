import Density.Tiles

/-! Aggregation after the common tuple and its internal edges have been fixed. The second pair has no internal-edge test. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

def Mark.pair (M : Mark V Ω) (B : Reader V Ω) (z : Twin V Ω) : Tile :=
  ⟨edge B M z,M.tag z.1,M.tag z.2⟩

def Mark.last (M : Mark V Ω) (z : Twin V Ω) : Tile :=
  ⟨false,M.tag z.1,M.tag z.2⟩

theorem Band.paid {I : Type*} [Fintype I] (m : I → ℝ)
    {s : Band} (h : s.valid=true) (six : Bool) (x y : I → Tile)
    (hl : 0 ≤ lawMean m (fun i=>(s.limit six (x i).e:ℝ)))
    (hs : ∀ b : Policy, b.valid=true →
      0 ≤ lawMean m (fun i=>(b.reading six (x i) (y i):ℝ))) :
    0 ≤ lawMean m (fun i=>(s.total six (x i) (y i):ℝ)) := by
  have H (t : List Policy) (ht : t.all Policy.valid=true) :
      0 ≤ lawMean m (fun i=>(due t six (x i) (y i):ℝ)) := by
    induction t with
    | nil => simp [due,lawMean]
    | cons b t ih =>
      simp only [List.all_cons,Bool.and_eq_true] at ht
      simp only [due,Int.cast_add,lawMean_add]
      exact add_nonneg (hs b ht.1) (ih ht.2)
  simp only [valid,Bool.and_eq_true] at h
  simp only [total,Int.cast_add,lawMean_add]
  exact add_nonneg hl (H _ h.1)

theorem Band.paid6 (ok : Certified.{u}) (h : Stage G w A p B)
    {s : Band} (hs : s.valid=true) (M : Mark V Ω) :
    0 ≤ lawMean (twice w p) (fun z=>(s.total true (M.pair B z) Tile.empty:ℝ)) := by
  refine Band.paid (twice w p) hs true (M.pair B) (fun _=>Tile.empty) ?_ ?_
  · simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hs
    simp only [limit,if_true,Int.cast_add,lawMean_add]
    exact add_nonneg (paid_limit h hs.2.1 M true) (paid_limit h hs.2.2 M false)
  · exact fun _ hb=>Policy.paid6 ok h hb M

theorem Band.paid4 (ok : Certified.{u}) (h : Stage G w A p B)
    {s : Band} (hs : s.valid=true) (M : Mark V Ω) :
    0 ≤ lawMean (productLaw (twice w p) (twice w p))
      (fun z=>(s.total false (M.pair B z.1) (M.last z.2):ℝ)) := by
  refine Band.paid (productLaw (twice w p) (twice w p)) hs false
    (fun z=>M.pair B z.1) (fun z=>M.last z.2) ?_ ?_
  · simp [limit,lawMean]
  · exact fun _ hb=>Policy.paid4 ok h hb M

end
end L128.Density
#print axioms L128.Density.Band.paid4
#print axioms L128.Density.Band.paid6
