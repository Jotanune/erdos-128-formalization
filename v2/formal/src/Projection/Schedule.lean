import Projection.Tariffs

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/- The expected prices are accumulated in two stages. The prices of all
    distinct packets are checked against the stabilizer sum. Every copy of
    a packet, including every repeated position, then contributes its price. -/
variable {r m : ℕ}

structure Schedule (r m : ℕ) where
  ctx : Context r m
  table : Directory
  graphList : Family
  blocks : List ℕ
  layout : Atlas
  transforms : Array Rotation

namespace Schedule

def Checked (d : Schedule r m) :=
  d.ctx.Valid ∧
  design r m m d.blocks=true ∧
  rotations r m d.transforms=true ∧
  Confirmed d.ctx d.graphList d.blocks d.layout d.transforms 0 d.graphList.size ∧
  d.table.Audited d.ctx 0 d.table.keys.size ∧
  ∀ k<d.layout.symbols.size,d.table.covers (d.layout.atom k)=true

def rates (d : Schedule r m) (q : Tariff) (P : Ordinate) (l t : ℕ) :=
  each (t-l) fun j=>let k:=l+j
                    P k == owed d.ctx d.table q (d.layout.atom k)

def Rates (d : Schedule r m) (q : Tariff) (P : Ordinate) (l t : ℕ) :=
  ∀ k,l≤k→k<t→P k=owed d.ctx d.table q (d.layout.atom k)

def volume (d : Schedule r m) (P : Ordinate) (i : ℕ) :=
  ((List.range d.blocks.length).map fun j=>P (d.layout.pin i j)).sum

def posted (d : Schedule r m) (P A : Ordinate) (l t : ℕ) :=
  each (t-l) fun j=>let i:=l+j
                    A i==d.volume P i

def Posted (d : Schedule r m) (P A : Ordinate) (l t : ℕ) :=
  ∀ i,l≤i→i<t→A i=d.volume P i

def Linked (d : Schedule r m) (q : Tariff) (A : Ordinate) :=
  ∃ P,d.Rates q P 0 d.layout.symbols.size ∧ d.Posted P A 0 d.graphList.size

variable {l j t : ℕ} {d : Schedule r m} {q : Tariff} {P A : Ordinate}

theorem rated (h : d.rates q P l t=true) : d.Rates q P l t := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact beq_iff_eq.mp he

theorem Rates.append (h : d.Rates q P l j) (g : d.Rates q P j t) : d.Rates q P l t := by
  intro i hl hu
  rcases lt_or_ge i j with he|he
  · exact h i hl he
  · exact g i he hu

theorem post (h : d.posted P A l t=true) : d.Posted P A l t := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact beq_iff_eq.mp he

theorem Posted.append (h : d.Posted P A l j) (g : d.Posted P A j t) : d.Posted P A l t := by
  intro i hl hu
  rcases lt_or_ge i j with he|he
  · exact h i hl he
  · exact g i he hu

theorem sum_nat (f : ℕ→ℤ) (n : ℕ) :
    (((List.range n).map f).sum:ℝ)=∑ j : Fin n,(f j.val:ℝ) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.sum_append,Int.cast_add,ih,Fin.sum_univ_castSucc]
    simp

theorem Linked.bill_eq (e : d.Linked q A) (h : d.Checked) {i : ℕ} (hi : i<d.graphList.size) :
    (A i:ℝ)=bill d.layout d.blocks.length i d.ctx (atFace d.table q) := by
  obtain ⟨P,hP,hA⟩:=e
  rw [hA _ (Nat.zero_le _) hi,volume,sum_nat,bill]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨_,_,_,hc,ha,hk⟩:=h
  have hz:=(hc i (Nat.zero_le _) hi _ j.isLt).1
  rw [hP _ (Nat.zero_le _) hz]
  exact owed_eq q ha (hk _ hz)

theorem Linked.mean [Fintype V] (e : d.Linked q A) (h : d.Checked)
    (tf : TriangleFree G) (w : V→ℝ) (c : Complete.{u} (r+(m+m)) d.graphList) :
    expect tf w c (fun i=>(A i:ℝ))=(r+(m+m)).factorial*
      lawMean (iid w (r+(m+m))) (invoice r m d.ctx.T d.ctx.dec G (atFace d.table q)) := by
  apply sym_expect
  intro i hi x hx
  rw [e.bill_eq h hi]
  exact billed h.1 h.2.1 h.2.2.1 h.2.2.2.1 _ hi hx

theorem Linked.positive [Fintype V] (e : d.Linked q A) (h : d.Checked)
    (tf : TriangleFree G) (hw : Normalized w) (c : Complete.{u} (r+(m+m)) d.graphList)
    (hs : Safe r m d.ctx.T G w (atFace d.table q)) :
    0 ≤ expect tf w c (fun i=>(A i:ℝ)) := by
  rw [e.mean h tf w c]
  exact mul_nonneg (by positivity) (safe_invoice hw hs _)

end Schedule

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Schedule.rated
#print axioms L128.Bound23.Price.Projection.Schedule.Rates.append
#print axioms L128.Bound23.Price.Projection.Schedule.post
#print axioms L128.Bound23.Price.Projection.Schedule.Posted.append
#print axioms L128.Bound23.Price.Projection.Schedule.sum_nat
#print axioms L128.Bound23.Price.Projection.Schedule.Linked.bill_eq
#print axioms L128.Bound23.Price.Projection.Schedule.Linked.mean
#print axioms L128.Bound23.Price.Projection.Schedule.Linked.positive
