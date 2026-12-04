import Main_ControlIntervalsPacked

namespace SparseHalfSuite.ControlIntervals
open Finset
def tally {n : Nat} {R : Type} [AddCommMonoid R] (f : Fin n → R) : R := ((List.finRange n).map f).sum
theorem tally_sum {n : Nat} {R : Type} [AddCommMonoid R] (f : Fin n → R) : tally f=∑ i,f i := by
  rw [tally,←List.sum_toFinset f (List.nodup_finRange n)]
  have eq : (List.finRange n).toFinset=univ := by ext;simp
  rw [eq]

structure Book (n : Nat) where
  mask : Fin n → Nat
  u : Fin n → Int
  f : Fin n → Int
  col : Fin n → Nat
  dg : Fin n → Int
  price : Fin n → Int
  vSum : Fin n → Int
  errs : Fin n → Int
  N : Int
  D : Int
  S : Int
  med : Int
  offset : Int
  lim : Nat
  low : ℚ
  high : ℚ

def adj {n} (d : Book n) (i j : Fin n) : Bool := (d.mask i).testBit j.val
def A {n} (d : Book n) (i j : Fin n) : Int := if adj d i j then 1 else 0
def hv {n} (d : Book n) (i k : Fin n) : Int := digit (d.col k) i.val - d.offset
def actualGram {n} (d : Book n) (i j : Fin n) : Int := ∑ k,hv d i k*hv d j k
def Cnum {n} (d : Book n) (i j : Fin n) : Int := d.u i*A d i j*d.u j*d.S^2
def realErr {n} (d : Book n) (i j : Fin n) : Int := Cnum d i j-2*d.N^2*actualGram d i j
def gramAt {n} (d : Book n) (z : Nat) (i j : Fin n) : Int :=
  digit z j.val - d.offset*(d.vSum i+d.vSum j)+(n:Int)*d.offset^2

@[noinline] def rowCharge {n} (d : Book n) (i : Fin n) (z : Nat) : Int :=
  tally (fun j=>|Cnum d i j-2*d.N^2*gramAt d z i j|)

def rowTest {n} (d : Book n) (i : Fin n) : Bool :=
  let v (k : Fin n) := digit (d.col k) i.val
  let z := tally (fun k=>v k*d.col k)
  decide (0<d.u i ∧ 0≤d.f i ∧ d.f i*d.N≤d.u i*d.D ∧ adj d i i=false ∧
    (∀ j,adj d i j=adj d j i) ∧ (∀ k,v k≤d.lim) ∧
    tally (fun k=>(v k:Int))=d.vSum i ∧ tally (fun j=>A d i j*d.u j)=d.dg i ∧
    tally (fun j=>A d i j*d.f j)=d.price i ∧
    rowCharge d i z=d.errs i)

def totalTest {n} (d : Book n) : Bool :=
  decide (0<d.N ∧ 0<d.D ∧ 0<d.S ∧ n*(d.lim*d.lim)<radix ∧
    tally d.u=d.N ∧ 2*tally d.f=d.D ∧
    (tally (fun i=>d.u i*d.dg i)*d.S^2-tally d.errs : ℚ)/(8*(d.N:ℚ)^2*(d.S:ℚ)^2)
      -(tally (fun i=>d.u i*|d.dg i-d.med|):ℚ)/(4*(d.N:ℚ)^2)=d.low ∧
    (tally (fun i=>d.f i*d.price i):ℚ)/(2*(d.D:ℚ)^2)=d.high)

def Rows {n} (d : Book n) : Prop := ∀ i,rowTest d i=true

theorem row_facts {n} {d : Book n} (r : Rows d) (i : Fin n) :
    0<d.u i ∧ 0≤d.f i ∧ d.f i*d.N≤d.u i*d.D ∧ adj d i i=false ∧
    (∀ j,adj d i j=adj d j i) ∧ (∀ k,digit (d.col k) i.val≤d.lim) ∧
    (∑ k,(digit (d.col k) i.val:Int))=d.vSum i ∧
    (∑ j,A d i j*d.u j)=d.dg i ∧ (∑ j,A d i j*d.f j)=d.price i ∧
    (∑ j,|Cnum d i j-2*d.N^2*gramAt d (packedProduct d.col i) i j|)=d.errs i := by
  simpa only [rowTest,decide_eq_true_eq,rowCharge,tally_sum,packedProduct] using r i

theorem gram_exact {n} {d : Book n} (r : Rows d) (room : n*(d.lim*d.lim)<radix) (i j : Fin n) :
    gramAt d (packedProduct d.col i) i j=actualGram d i j := by
  have sm a := (row_facts r a).2.2.2.2.2.2.1
  unfold gramAt actualGram hv
  rw [packed_entry d.col (fun i=>(row_facts r i).2.2.2.2.2.1) room i j,←sm i,←sm j]
  push_cast
  have expand (k : Fin n) : ((digit (d.col k) i.val:Int)-d.offset)*((digit (d.col k) j.val:Int)-d.offset)=
      (digit (d.col k) i.val:Int)*digit (d.col k) j.val-d.offset*(digit (d.col k) i.val+digit (d.col k) j.val :Int)+d.offset^2 := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,mul_add,mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem err_row {n} {d : Book n} (r : Rows d) (room : n*(d.lim*d.lim)<radix) (i : Fin n) :
    (∑ j,|realErr d i j|)=d.errs i := by
  have p := (row_facts r i).2.2.2.2.2.2.2.2.2
  simpa only [realErr,gram_exact r room] using p

def span {n} (d : Book n) (lo len : Nat) : Bool :=
  (List.range' lo len).all fun j => if h:j<n then rowTest d ⟨j,h⟩ else false

theorem in_span {n} {d : Book n} {lo len : Nat} (h : span d lo len=true)
    (i : Fin n) (left : lo ≤ i.val) (right : i.val < lo+len) : rowTest d i=true := by
  have mem : i.val ∈ List.range' lo len := List.mem_range'.mpr ⟨i.val-lo,by omega,by simp;omega⟩
  have := List.all_eq_true.mp h i.val mem
  simpa only [dif_pos i.isLt] using this

end SparseHalfSuite.ControlIntervals
#print axioms SparseHalfSuite.ControlIntervals.tally_sum
#print axioms SparseHalfSuite.ControlIntervals.row_facts
#print axioms SparseHalfSuite.ControlIntervals.gram_exact
#print axioms SparseHalfSuite.ControlIntervals.err_row
#print axioms SparseHalfSuite.ControlIntervals.in_span
