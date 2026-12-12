import Projection.Deposit.Flat
import Fork.Project
import Projection.Affine

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Cover
def ledger (s : Chart) (x y : Fork.Row) : Affine :=
  ⟨fun i=>s.hi*Fork.atI x i-s.lo*Fork.atI y i,
   fun i=>10000*(Fork.atI y i-Fork.atI x i)⟩
def invoice (a : Sheet) (s : Chart) (X Y : Fork.Grid) :=
  ledger s (Fork.output a s.stamp X) (Fork.output a s.stamp Y)
def adjust (l r : ℝ) (s : Fork.Stamp) (X Y : Fork.Grid) (t : Tile) :=
  l*(s.value X t:ℝ)+r*(s.value Y t:ℝ)
theorem price_sum (l r : ℝ) (s : Fork.Stamp) (X Y : Fork.Grid) (T : List Tile) :
    (T.map (adjust l r s X Y)).sum=
      l*(T.map fun t=>(s.value X t:ℝ)).sum+r*(T.map fun t=>(s.value Y t:ℝ)).sum := by
  induction T with
  | nil=>simp
  | cons a t ih=>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
    unfold adjust;ring

theorem on_prices [Fintype V] (w : V→ℝ) (s : Fork.Stamp) (l r : ℝ) (r0 : ℕ→V)
    (X Y : Fork.Grid) :
    onPairs G w r0 (adjust l r s X Y)=
      l*onPairs G w r0 (fun t=>(s.value X t:ℝ))+
      r*onPairs G w r0 (fun t=>(s.value Y t:ℝ)) := by
  simp only [onPairs,adjust,lawMean_add,lawMean_smul]

theorem collected {a : Sheet} (ha : Proof 0 410 a) {s : Chart} (hs : s.stamp.test=true)
    {X Y : Fork.Grid} [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    (h : ∀ r,s.stamp.field.matches G r →
      0≤((s.hi:ℝ)-10000*density G w)*
        Fork.form s.stamp.n (s.stamp.law G w r) X+
        (10000*density G w-s.lo)*Fork.form s.stamp.n (s.stamp.law G w r) Y) :
    Affine.Good tf w (invoice a s X Y) := by
  let l:ℝ:=s.hi-10000*density G w
  let u:ℝ:=10000*density G w-s.lo
  let F:=adjust l u s.stamp X Y
  have he (i : ℕ) (hi : i∈Finset.range book8.size) :
      (invoice a s X Y).value (density G w) i =
      ((contents s.stamp.field i).map F).sum := by
    dsimp only [invoice,ledger,Affine.value,F,l,u]
    push_cast
    rw [Fork.output_cast ha hs (Finset.mem_range.mp hi),
      Fork.output_cast ha hs (Finset.mem_range.mp hi),price_sum]
    ring
  have ht:pass (edge s.stamp.field.edges) s.stamp.field.roots=true :=
    (Fork.Stamp.setup hs).2.1
  unfold Affine.Good
  rw [plain8]
  change 0 ≤ ∑ i∈Finset.range book8.size,(Universal.Terminal.plain tf).P w i * (invoice a s X Y).value (density G w) i
  rw [Finset.sum_congr rfl (fun i hi=>congrArg (fun z=>(Universal.Terminal.plain tf).P w i*z) (he i hi)),
      transport tf w ht (Or.inl rfl) F]
  refine mul_nonneg (by norm_num) (conditional_four hw rfl F ?_)
  intro r hr
  rw [show F=adjust l u s.stamp X Y by rfl,on_prices,
    Fork.Stamp.quartic hs tf hr w X,Fork.Stamp.quartic hs tf hr w Y]
  exact h r hr

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.price_sum
#print axioms L128.Bound23.Price.Projection.Deposit.on_prices
#print axioms L128.Bound23.Price.Projection.Deposit.collected
