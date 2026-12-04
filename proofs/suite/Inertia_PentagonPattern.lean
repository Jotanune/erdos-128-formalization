import Inertia_PentagonFrame
open R3Spectral
namespace SparseHalfSuite.PentagonFrame
open Schur FiniteCheck.Pentagon
noncomputable section
variable {J : Type}

def bit (b : Bool) : ℝ := if b then 1 else 0
def trace (A : M J) (c : Fin 5→J) (v : J) (p : Fin 5) : Bool := decide (A (c p) v=1)
def expand (c : Fin 5→J) (u v : J) (i : Fin 7) : J :=
  if hi : i.val<5 then c ⟨i.val,hi⟩ else if i.val=5 then u else v

theorem bit_entry (A : M J) (tf : R4Sphere.TF A) (u v : J) : bit (decide (A u v=1))=A u v := by
  rcases tf.entries u v with h|h <;> simp [h,bit]

theorem trace_cases (A : M J) (tf : R4Sphere.TF A) (c : Fin 5→J)
    (pent : ∀ i j,A (c i) (c j)=bit (adjacent i j)) (v : J) :
    (∀ i,trace A c v i=false) ∨ (∃ r,trace A c v=singleton r) ∨ ∃ r,trace A c v=pair r := by
  have law (i j : Fin 5) (iv : trace A c v i=true) (jv : trace A c v j=true) : adjacent i j=false := by
    have vi : A v (c i)=1 := (tf.symmetry _ _).trans (of_decide_eq_true iv)
    have jv' : A (c j) v=1 := of_decide_eq_true jv
    have h := tf.triangle (c i) (c j) v
    rw [pent,vi,jv'] at h
    cases b : adjacent i j with
    | false=>rfl
    | true=>simp [bit,b] at h
  rcases profiles (trace A c v) law with empty|⟨r,h⟩|⟨r,h⟩
  · exact Or.inl empty
  · exact Or.inr (Or.inl ⟨r,funext h⟩)
  · exact Or.inr (Or.inr ⟨r,funext h⟩)

theorem read_pattern (A : M J) (tf : R4Sphere.TF A) (c : Fin 5→J)
    (pent : ∀ i j,A (c i) (c j)=bit (adjacent i j)) (u v : J) (i j : Fin 7) :
    A (expand c u v i) (expand c u v j)=bit (pattern (trace A c u) (trace A c v) (decide (A u v=1)) i j) := by
  by_cases hi : i.val<5 <;> by_cases hj : j.val<5
  · simpa only [expand,pattern,dif_pos hi,dif_pos hj] using pent ⟨i.val,hi⟩ ⟨j.val,hj⟩
  · by_cases s : j.val=5 <;> simp only [expand,pattern,dif_pos hi,dif_neg hj,s,if_true,if_false,dif_neg (Nat.lt_irrefl 5),trace,bit_entry A tf]
  · by_cases s : i.val=5 <;> simp only [expand,pattern,dif_neg hi,dif_pos hj,s,if_true,if_false,dif_neg (Nat.lt_irrefl 5),trace,bit_entry A tf] <;> exact tf.symmetry _ _
  · by_cases s : i.val=5 <;> by_cases t : j.val=5
    · have eq : i=j := Fin.ext (s.trans t.symm)
      simp [expand,pattern,hi,hj,s,t,eq,bit,tf.diagonal]
    · have ne : i≠j := fun e=>t (e ▸ s)
      have differ : (i==j)=false := beq_eq_false_iff_ne.mpr ne
      simp [expand,pattern,hi,hj,s,t,bne,differ,bit_entry A tf]
    · have ne : i≠j := fun e=>s (e ▸ t)
      have differ : (i==j)=false := beq_eq_false_iff_ne.mpr ne
      simp [expand,pattern,hi,hj,s,t,bne,differ,bit_entry A tf,tf.symmetry v u]
    · have eq : i=j := Fin.ext (by omega)
      simp [expand,pattern,hi,hj,s,t,eq,bit,tf.diagonal]

theorem block_bit (e : Extension) (i j : e.vertices) : bit (onBlock e i j)=baseReal e i j := by
  unfold onBlock bit baseReal adjacencyZ;split <;> simp_all

def HasBlock (A : M J) (e : Extension) := ∃ φ : e.vertices→J,∀ i j,A (φ i) (φ j)=baseReal e i j

theorem embed_pattern (e : Extension) (A : M J) (tf : R4Sphere.TF A) (c : Fin 5→J)
    (pent : ∀ i j,A (c i) (c j)=bit (adjacent i j)) (u v : J) (f : e.vertices→Fin 7)
    (agreement : ∀ i j,pattern (trace A c u) (trace A c v) (decide (A u v=1)) (f i) (f j)=onBlock e i j) :
    HasBlock A e := by
  refine ⟨expand c u v ∘ f,fun i j=>?_⟩
  exact (read_pattern A tf c pent u v (f i) (f j)).trans ((congrArg bit (agreement i j)).trans (block_bit e i j))
end
end SparseHalfSuite.PentagonFrame
#print axioms SparseHalfSuite.PentagonFrame.bit_entry
#print axioms SparseHalfSuite.PentagonFrame.trace_cases
#print axioms SparseHalfSuite.PentagonFrame.read_pattern
#print axioms SparseHalfSuite.PentagonFrame.block_bit
#print axioms SparseHalfSuite.PentagonFrame.embed_pattern
