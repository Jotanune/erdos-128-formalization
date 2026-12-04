import Main_PolicyTerminalPhysical
import R2_Replay
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def integerEdge (g : Graph) (v : Array ℕ) (i j : ℕ) : ℕ := if g.adj i j then v[i]!*v[j]! else 0

theorem fold_add_edges {K : Type} (f : K→ℕ) (l : List K) (n : ℕ) :
    l.foldl (fun a i=>a+f i) n = n+(l.map f).sum := by
  induction l generalizing n with
  | nil=>simp
  | cons i l ih=>simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

theorem lower_integer_energy (g : Graph) (v : Array ℕ) :
    R2Replay.energyNumer g v=∑ i∈range v.size,∑ j∈range i,integerEdge g v i j := by
  unfold R2Replay.energyNumer
  have item (a i j : ℕ) : (if g.adj i j then a+v[i]!*v[j]! else a)=a+integerEdge g v i j := by cases h : g.adj i j <;> simp [h,integerEdge]
  simp only [item,fold_add_edges,zero_add]
  have row (f : ℕ→ℕ) (n : ℕ) : ((List.range n).map f).sum=∑ i∈range n,f i := by
    induction n with
    | zero=>simp
    | succ n ih=>simp [List.range_succ,ih,sum_range_succ]
  simp only [row]

theorem lower_physical_energy (g : Graph) (v : Array ℕ) (sz : v.size=g.units.size)
    (good : g.valid=true) (c : ℝ) :
    (R2Replay.energyNumer g v:ℝ)*c^2=SparseHalfSuite.energy (fullAdj g) (fun i=>(v[i.val]!:ℝ)*c) := by
  let x (i : ℕ):=(v[i]!:ℝ)*c
  obtain ⟨_,_,sy,diag⟩:=valid_full_graph g good
  rw [←graph_physical_price g x (fullAdj g) (fun _ _=>rfl) sy diag,counted_price,Finset.sum_comm]
  have symmetric (i j : Fin g.units.size) : edgePrice g x i.val j.val=edgePrice g x j.val i.val := by
    have link (a b : Fin g.units.size) : edgePrice g x a.val b.val=fullAdj g a b*x a.val*x b.val := by
      unfold edgePrice fullAdj;cases g.adj a.val b.val <;> simp
    rw [link,link,sy i j];ring
  have factor (i j : ℕ) : (integerEdge g v i j:ℝ)*c^2=edgePrice g x i j := by
    unfold integerEdge edgePrice x;cases g.adj i j <;> simp;ring
  rw [lower_integer_energy,sz,Nat.cast_sum,Finset.sum_mul,←Fin.sum_univ_eq_sum_range (fun i=>((∑ j∈range i,integerEdge g v i j:ℕ):ℝ)*c^2)]
  apply sum_congr rfl;intro i _
  rw [Nat.cast_sum,sum_mul]
  simp only [factor]
  calc
    _ = ∑ j∈(range g.units.size).filter (fun j : ℕ => LT.lt j i.val),edgePrice g x i.val j := by
      have sets : range i.val = (range g.units.size).filter (fun j : ℕ => LT.lt j i.val) := by
        ext j;simp only [mem_filter,mem_range];have h:=i.isLt;omega
      rw [sets]
    _ = ∑ j : Fin g.units.size,if LT.lt j.val i.val then edgePrice g x i.val j.val else 0 := by
      rw [sum_filter,Fin.sum_univ_eq_sum_range (fun j : ℕ => if LT.lt j i.val then edgePrice g x i.val j else 0)]
    _ = _ := sum_congr rfl (fun j _=>by rw [symmetric i j];rfl)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.fold_add_edges
#print axioms SparseHalfSuite.ReplayBounds.lower_integer_energy
#print axioms SparseHalfSuite.ReplayBounds.lower_physical_energy
