import Projection.Pair

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


theorem coupled [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    {r m : ℕ} {T : Book} {c : Palette} {rows : List Marker} {ds : List ℕ}
    {v : ℕ→ℕ→ℕ} {b : Family} {k a : Blocks} {x y : Array ℤ} {n : ℕ}
    (complete : Complete.{u} (r+(m+m)) b) (h : Markers r m rows ds) (hs : Mirrored rows)
    (hp : Located (r+m) T b ds v 0 b.size) (hc : Colours (r+m) T c 0 T.size)
    (hk : k.Marked 0 k.grids.size) (ha : a.Marked 0 a.grids.size)
    (hn : b.size=n)
    (hd : Compiled ⟨k,a,rows,fun i=>tie r m T c (v i),x,y⟩ 0 n) :
    0 ≤ expect tf w complete (fun i=>(x[i]?.getD 0:ℝ)) ∧
    0 ≤ expect tf w complete (fun i=>(y[i]?.getD 0:ℝ)) := by
  refine ⟨paired_positive tf hw complete h hs hp hc hk ?_,
          paired_positive tf hw complete h hs hp hc ha ?_⟩
  · intro i hi; rw [hn] at hi
    exact (Compiled.equal hd i (Nat.zero_le i) hi).1
  · intro i hi; rw [hn] at hi
    exact (Compiled.equal hd i (Nat.zero_le i) hi).2

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.coupled
