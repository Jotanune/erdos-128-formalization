import Projection.Twins

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Parallel where
  a : Blocks
  b : Blocks
  rows : List Marker
  point : ℕ→Marker→ℕ×ℕ
  left : Array ℤ
  right : Array ℤ

def packed (p : Parallel) (i : ℕ) (xs : List Marker) :=
  xs.foldl (fun (v : ℤ×ℤ) g=>
    let z:=p.point i g
    (v.1+p.a.cost z.1 z.2,v.2+p.b.cost z.1 z.2)) (0,0)

def Parallel.part (p : Parallel) (i : ℕ) := (p.left[i]?.getD 0,p.right[i]?.getD 0)
def check (p : Parallel) (l u : ℕ) :=
  each (u-l) fun j=>let i:=l+j; packed p i (p.rows.filter primary)==p.part i

def Compiled (p : Parallel) (l u : ℕ) :=
  ∀ i,l≤i→i<u→packed p i (p.rows.filter primary)=p.part i

variable {p : Parallel} {l t u : ℕ}
theorem checked (h : check p l u=true) : Compiled p l u := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact beq_iff_eq.mp he

theorem Compiled.join (h : Compiled p l t) (f : Compiled p t u) : Compiled p l u := by
  intro i hl hu
  rcases lt_or_ge i t with he|he
  · exact h i hl he
  · exact f i he hu

theorem packed_eq (p : Parallel) (i : ℕ) (xs : List Marker) :
    packed p i xs=(subtotal p.a xs (p.point i),subtotal p.b xs (p.point i)) := by
  let f := fun (v : ℤ×ℤ) g=>
    let z:=p.point i g
    (v.1+p.a.cost z.1 z.2,v.2+p.b.cost z.1 z.2)
  have he (v : ℤ×ℤ) :
      xs.foldl f v=(v.1+subtotal p.a xs (p.point i),v.2+subtotal p.b xs (p.point i)) := by
    induction xs generalizing v with
    | nil=>simp [subtotal]
    | cons g xs ih=>
      rw [List.foldl_cons,ih]
      simp only [subtotal,List.map_cons,List.sum_cons,f,add_assoc]
  simpa only [zero_add] using he (0,0)

theorem Compiled.equal (h : Compiled p l u) (i : ℕ) (hl : l≤i) (hu : i<u) :
    subtotal p.a (p.rows.filter primary) (p.point i)=p.left[i]?.getD 0 ∧
    subtotal p.b (p.rows.filter primary) (p.point i)=p.right[i]?.getD 0 := by
  have he:=h i hl hu
  rw [packed_eq,Parallel.part,Prod.mk.injEq] at he
  exact he

theorem paired_positive [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
    {r m : ℕ} {T : Book} {c : Palette} {rows : List Marker} {ds : List ℕ}
    {v : ℕ→ℕ→ℕ} {b : Family} {k : Blocks}
    (complete : Complete.{u} (r+(m+m)) b) (h : Markers r m rows ds) (hs : Mirrored rows)
    (hp : Located (r+m) T b ds v 0 b.size) (hc : Colours (r+m) T c 0 T.size)
    (ha : k.Marked 0 k.grids.size) {z : Array ℤ}
    (hd : ∀ i < b.size,subtotal k (rows.filter primary) (tie r m T c (v i))=z[i]?.getD 0) :
    0 ≤ expect tf w complete (fun i=>(z[i]?.getD 0:ℝ)) := by
  have hh:=frame_positive tf hw complete h hp hc (Blocks.positive ha)
  have hm : expect tf w complete
      (fun i=>frameTotal rows (tie r m T c (v i)) (fun a b=>k.cost a b))=
      expect tf w complete (fun i=>2*(z[i]?.getD 0:ℝ)) := by
    apply expect_eq
    intro i hi
    rw [←subtotal_cast,half k hs,hd i hi]
    push_cast; rfl
  rw [hm,expect_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.checked
#print axioms L128.Bound23.Price.Projection.Compiled.join
#print axioms L128.Bound23.Price.Projection.packed_eq
#print axioms L128.Bound23.Price.Projection.Compiled.equal
#print axioms L128.Bound23.Price.Projection.paired_positive
