import Projection.Statement

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/-- A raw label is reduced only within the block of free positions.
    Each column stores its reduced labels for *all* automorphisms of its root. -/
structure Directory where
  tag : ℕ → ℕ
  width : ℕ
  index : Array ℕ
  keys : Array (ℕ×ℕ)
  offsets : Array ℕ
  labels : Array ℕ

namespace Directory
variable {r m : ℕ} {u : Context r m} {b : Directory}

def keyOf (k : ℕ) := (k/8192,k%8192)
def who (b : Directory) (i : ℕ) := b.keys[i]?.getD (0,0)
def locate (b : Directory) (h z : ℕ) := b.index[h*b.width+z]?.getD 0
def row (b : Directory) (i : ℕ) :=
  (b.labels.extract (b.offsets[i]?.getD 0) (b.offsets[i+1]?.getD 0)).toList
def covered (b : Directory) (h z : ℕ) :=
  let i:=b.locate h z
  decide (i<b.keys.size) && (b.who i==(h,z))
def covers (b : Directory) (p : Packet) :=
  b.covered p.h p.a && b.covered p.h p.b

def traces (b : Directory) (u : Context r m) (z : ℕ) : List ℕ→List ℕ→Bool
  | [],[] => true
  | d::ds,v::vs =>
    (u.free.all fun f=>b.tag (rearrange r m z (atPos d) (atPos f))==v) &&
    traces b u z ds vs
  | _,_ => false

def audit (b : Directory) (u : Context r m) (l t : ℕ) :=
  each (t-l) fun i=>
    let k:=l+i
    let a:=b.who k
    b.traces u a.2 (u.stab.all a.1) (b.row k)
def Audited (b : Directory) (u : Context r m) (l t : ℕ) :=
  ∀ i,l≤i→i<t→b.traces u (b.who i).2 (u.stab.all (b.who i).1) (b.row i)=true

variable {l j t : ℕ}
theorem audited (h : b.audit u l t=true) : b.Audited u l t := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact he

theorem Audited.append (h : b.Audited u l j) (f : b.Audited u j t) : b.Audited u l t := by
  intro i hl hu
  rcases lt_or_ge i j with he|he
  · exact h i hl he
  · exact f i he hu

theorem Audited.located (h : b.Audited u 0 b.keys.size) {i z : ℕ} (e : b.covered i z=true) :
    b.traces u z (u.stab.all i) (b.row (b.locate i z))=true := by
  simp only [covered,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  have hk:=h _ (Nat.zero_le _) e.1
  rw [e.2] at hk
  exact hk
end Directory

abbrev Tariff := ℕ → ℕ → ℕ → Bool → ℤ

def atFace (b : Directory) (q : Tariff) : Fee := fun h a c e=>(q h (b.tag a) (b.tag c) e:ℝ)

variable {r m : ℕ} {u : Context r m} {b : Directory} {p : Packet}

def owed (u : Context r m) (b : Directory) (q : Tariff) (p : Packet) : ℤ :=
  let a:=b.row (b.locate p.h p.a)
  let c:=b.row (b.locate p.h p.b)
  (u.free.length:ℤ)^2*((a.zip c).map fun v=>q p.h v.1 v.2 p.cross).sum

theorem tally (q : Tariff) {ds a c : List ℕ}
    (h : b.traces u p.a ds a=true) (e : b.traces u p.b ds c=true) :
    ((u.free.length:ℤ)^2*((a.zip c).map fun v=>q p.h v.1 v.2 p.cross).sum:ℝ)=
    (ds.map fun d=>
     (u.free.map fun f=>(u.free.map fun g=>entryFee r m (atFace b q) p d f g).sum).sum).sum := by
  induction ds generalizing a c with
  | nil=> cases a <;> cases c <;> simp_all [Directory.traces]
  | cons d ds ih=>
    cases a with
    | nil=>simp [Directory.traces] at h
    | cons x a=>
      cases c with
      | nil=>simp [Directory.traces] at e
      | cons y c=>
        simp only [Directory.traces,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h e
        have i:=ih h.2 e.2
        have j : (u.free.map fun f=>(u.free.map fun g=>entryFee r m (atFace b q) p d f g).sum)=
            u.free.map (fun _=>(u.free.map fun _=>(q p.h x y p.cross:ℝ)).sum) := by
          apply List.map_congr_left
          intro f hf
          congr 1
          apply List.map_congr_left
          intro g hg
          simp only [entryFee,atFace,h.1 f hf,e.1 g hg]
        rw [List.zip_cons_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,j,←i]
        simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Int.cast_add,Int.cast_natCast]
        ring

theorem owed_eq (q : Tariff) (h : b.Audited u 0 b.keys.size) (e : b.covers p=true) :
    (owed u b q p:ℝ)=amount u (atFace b q) p := by
  rw [Directory.covers,Bool.and_eq_true] at e
  simpa only [owed,amount,Int.cast_mul,Int.cast_pow] using
    tally (p:=p) q (h.located e.1) (h.located e.2)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Directory.audited
#print axioms L128.Bound23.Price.Projection.Directory.Audited.append
#print axioms L128.Bound23.Price.Projection.Directory.Audited.located
#print axioms L128.Bound23.Price.Projection.tally
#print axioms L128.Bound23.Price.Projection.owed_eq
