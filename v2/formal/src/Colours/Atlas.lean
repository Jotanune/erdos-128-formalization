import Colours.Paint
import Colours.Maximum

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

def properB (v : View) := (List.finRange 6).all fun i=>
  (List.finRange 6).all fun j=> !v.adj i j || v.col i != v.col j

theorem properB_true {v : View} (h : v.proper) : properB v=true := by
  refine List.all_eq_true.mpr fun i _=>List.all_eq_true.mpr fun j _=>?_
  cases e : v.adj i j with
  | false=>rfl
  | true=>simp [h i j e]

def identical (v w : View) := (List.finRange 6).all fun i=>
  v.col i == w.col i && (List.finRange 6).all fun j=>v.adj i j==w.adj i j

theorem identical_sound {v w : View} (h : identical v w=true) : v=w := by
  have H (i:Fin 6) : (v.col i==w.col i)=true ∧ ((List.finRange 6).all
      fun j=>v.adj i j == w.adj i j)=true := by
    rw [← Bool.and_eq_true]
    exact List.all_eq_true.mp h i (List.mem_finRange i)
  have a : v.col=w.col := funext fun i=>beq_iff_eq.mp (H i).1
  have b : v.adj=w.adj := funext fun i=>funext fun j=>
    beq_iff_eq.mp (List.all_eq_true.mp (H i).2 j (List.mem_finRange j))
  cases v
  cases w
  exact congrArg₂ View.mk a b

def seedView (D : Array ℕ) (i : ℕ) : View :=
  let v:=D.getD i 0
  paint (v/729) (v%729)

def accepts (D : Array ℕ) (v : View) (z : ℕ) : Bool :=
  decide (index z<D.size) && permutation 6 z && permutation 3 (z >>> 64) &&
    identical (v.order (asMap 5 z) (asMap 2 (z >>> 64))) (seedView D (index z))

def covered (D T : Array ℕ) := each book6.size fun j=>each 729 fun c=>
  !properB (paint j c) || accepts D (paint j c) (T.getD (729*j+c) 0)

def Complete (D : Array ℕ) (q : Bill) := ∀ i<D.size, Defeats q (seedView D i)

theorem accepts_sound {D : Array ℕ} {v : View} {z : ℕ} {q : Bill}
    (h : accepts D v z=true) (ok : Complete D q) : Defeats q v := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨σ,hs⟩:=perm_valid h.1.1.2
  obtain ⟨τ,ht⟩:=perm_valid h.1.2
  have eq:=identical_sound h.2
  rw [asMap_eq (n:=5) hs,asMap_eq (n:=2) ht] at eq
  apply transfer_defeat σ τ
  rw [eq]
  exact ok _ h.1.1.1

theorem covered_sound {D T : Array ℕ} {q : Bill}
    (h : covered D T=true) (ok : Complete D q) : Terminal q := by
  intro v hv
  obtain ⟨j,hj,c,hc,σ,hp,he⟩:=paint_coverage v hv
  apply transfer_defeat σ (Equiv.refl _)
  rw [he]
  have H:=each_iff.mp (each_iff.mp h j hj) c hc
  rw [properB_true hp] at H
  exact accepts_sound H ok

def accepted (q : Bill) (L C : List ℕ) (D : Array ℕ) (start n : ℕ) :=
  each n fun i=>decide (testView L C q (seedView D (start+i)) < 0)

def Ready (D : Array ℕ) (q : Bill) (start n : ℕ) :=
  ∀ i<n, Defeats q (seedView D (start+i))

theorem accept_signs {D : Array ℕ} {q : Bill} {L C : List ℕ} {start n : ℕ}
    (hl : complete 6 L=true) (hc : complete 3 C=true)
    (h : accepted q L C D start n=true) : Ready D q start n := by
  intro i hi
  exact testView_sound hl hc _ _ (of_decide_eq_true (each_iff.mp h i hi))

theorem append_ready {D : Array ℕ} {q : Bill} {start a b : ℕ}
    (h : Ready D q start a) (g : Ready D q (start+a) b) : Ready D q start (a+b) := by
  intro i hi
  by_cases e : i<a
  · exact h i e
  · have H:=g (i-a) (by omega)
    rw [show start+a+(i-a)=start+i by omega] at H
    exact H

theorem ready_complete {D : Array ℕ} {q : Bill} {n : ℕ}
    (size : D.size=n) (h : Ready D q 0 n) : Complete D q := by
  intro i hi
  simpa only [zero_add] using h i (hi.trans_eq size)

end
end L128.Colours
#print axioms L128.Colours.accepts_sound
#print axioms L128.Colours.covered_sound
#print axioms L128.Colours.accept_signs
#print axioms L128.Colours.append_ready
#print axioms L128.Colours.ready_complete
