import Colours.Group
import HostData.Plain6

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}


open L128.Host L128.Host.Plain

def shade (c : ℕ) (i : ℕ) : Fin 3 := ⟨(c/3^i)%3,Nat.mod_lt _ (by decide)⟩

theorem paint_exists {n : ℕ} (f : Fin n → Fin 3) :
    ∃ c<3^n, ∀ i:Fin n,shade c i.val=f i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩:=ih (fun i=>f i.succ)
    have h0 := (f 0).isLt
    refine ⟨(f 0).val+3*m,?_,?_⟩
    · rw [pow_succ]
      omega
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · apply Fin.ext
        simp only [shade,Fin.val_zero,pow_zero,Nat.div_one]
        omega
      · have hk : ((f 0).val+3*m)/3=m := by omega
        simp only [shade,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,hk]
        exact he j

def paint (j c : ℕ) : View :=
  ⟨fun i=>shade c i.val,fun i k=>edge (book6.get j) i.val k.val⟩

def View.simple (v : View) (h : v.ok) : SimpleGraph (Fin 6) where
  Adj i j := v.adj i j=true
  symm := by intro i j e; exact (h.2.1 j i).trans e
  loopless := by intro i e; exact h.1 i i e rfl

theorem View.triangle (v : View) (h : v.ok) : TriangleFree (v.simple h) := by
  intro i j k e1 e2 e3
  exact Bool.false_ne_true ((h.2.2 i j k e1 e2).symm.trans e3)

def View.proper (v : View) := ∀ i j,v.adj i j=true → v.col i ≠ v.col j

theorem paint_coverage (v : View) (h : v.ok) :
    ∃ (j : ℕ) (_ : j<book6.size) (c : ℕ) (_ : c<729) (σ : Order),
    (paint j c).proper ∧ v.order σ (Equiv.refl _)=paint j c := by
  obtain ⟨j,hj,σ,_,he⟩:=cover6 (v.simple h) ∅ (v.triangle h) (fun _=>rfl) (fun i=>i)
  obtain ⟨c,hc,hu⟩:=paint_exists (fun i=>v.col (σ i))
  refine ⟨j,hj,c,hc,σ,?_,?_⟩
  · intro i k a
    change shade c i.val≠shade c k.val
    rw [hu,hu]
    exact h.1 _ _ ((he i k).mp a)
  · unfold View.order paint
    congr 1
    · exact funext fun i=>(hu i).symm
    · funext i k
      exact Bool.eq_iff_iff.mpr (he i k).symm

end
end L128.Colours
#print axioms L128.Colours.paint_exists
#print axioms L128.Colours.paint_coverage
