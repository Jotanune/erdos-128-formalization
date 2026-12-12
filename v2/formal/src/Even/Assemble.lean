import Even.Transfer

/-! Simultaneous sum of the four possible even numbers of roots. -/
namespace L128.Bound23.Even
open Erdos128 Host Flags
variable {d0 d2 d4 d6 : Deck} {ds : List Nat}

def merge (ds : List Nat) (d0 d2 d4 d6 : Deck) (g : Nat) :=
  aggregate ds (cost 0 4 d0 g) + aggregate ds (cost 2 3 d2 g) +
    aggregate ds (cost 4 2 d4 g) + aggregate ds (cost 6 1 d6 g)

theorem count (hc : complete 8 ds = true) : ds.length = 40320 := by
  rw [complete,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  exact hc.1.1.trans (by decide)

theorem merged_lane {p : Nat} (h0 : d0.Valid) (h2 : d2.Valid) (h4 : d4.Valid) (h6 : d6.Valid)
    (hc : complete 8 ds = true) (hp : p < 14) (g : Nat) :
    decoded (merge ds d0 d2 d4 d6 g) p 161280 =
    decoded (aggregate ds (cost 0 4 d0 g)) p ds.length +
    decoded (aggregate ds (cost 2 3 d2 g)) p ds.length +
    decoded (aggregate ds (cost 4 2 d4 g)) p ds.length +
    decoded (aggregate ds (cost 6 1 d6 g)) p ds.length := by
  have H := count hc
  have ha := (h0.parsed H.le 0 4 g).1
  have hb := (h2.parsed H.le 2 3 g).1
  have hd := (h4.parsed H.le 4 2 g).1
  have he := (h6.parsed H.le 6 1 g).1
  rw [H] at ha hb hd he
  have hu := (add_small ha hb (by decide)).1
  have hv := (add_small hu hd (by decide)).1
  unfold merge
  rw [H,show 161280 = ((40320:Nat)+40320+40320)+40320 from rfl,
    add_decoded hv he (by decide) hp,add_decoded hu hd (by decide) hp,
    add_decoded ha hb (by decide) hp]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Set V} {b : Book}
  {w : V → ℝ} {p : Nat}

theorem merged_positive (h0 : d0.Valid) (h2 : d2.Valid) (h4 : d4.Valid) (h6 : d6.Valid)
    (hc : complete 8 ds = true) (c : Chart G s b 8) (hw : Normalized w) (hp : p < 14) :
    0 ≤ ∑ t ∈ Finset.range b.size, c.P w t *
      (decoded (merge ds d0 d2 d4 d6 (b.get t)) p 161280:ℝ) := by
  have hl := (count hc).le
  have ha := h0.transfer (r:=0) (k:=4) hc hl c hw hp
  have hb := h2.transfer (r:=2) (k:=3) hc hl c hw hp
  have hd := h4.transfer (r:=4) (k:=2) hc hl c hw hp
  have he := h6.transfer (r:=6) (k:=1) hc hl c hw hp
  simp only [merged_lane h0 h2 h4 h6 hc hp,Int.cast_add,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (add_nonneg (add_nonneg ha hb) hd) he

def atHost (z : Array Nat) (t : Nat) := z.getD t 0
def checkHosts (b : Book) (ds : List Nat) (d0 d2 d4 d6 : Deck) (z : Array Nat)
    (i n : Nat) : Bool :=
  each n fun j => merge ds d0 d2 d4 d6 (b.get (i+j)) == atHost z (i+j)

theorem checkHosts_iff {z : Array Nat} {i n : Nat} :
    checkHosts b ds d0 d2 d4 d6 z i n = true ↔
      ∀ j, i ≤ j → j < i+n → merge ds d0 d2 d4 d6 (b.get j) = atHost z j := by
  simp only [checkHosts,each_iff,beq_iff_eq]
  constructor
  · intro h j hj hh
    simpa only [Nat.add_sub_of_le hj] using h (j-i) (by omega)
  · intro h j hj
    exact h (i+j) (by omega) (by omega)

theorem checkHosts_more {z : Array Nat} {i m n : Nat}
    (h : checkHosts b ds d0 d2 d4 d6 z i m = true)
    (h' : checkHosts b ds d0 d2 d4 d6 z (i+m) n = true) :
    checkHosts b ds d0 d2 d4 d6 z i (m+n) = true := by
  rw [checkHosts_iff] at *
  intro t hl hu
  rcases Nat.lt_or_ge t (i+m) with h₀|h₀
  · exact h t hl h₀
  · exact h' t h₀ (by omega)

theorem paid_positive {z : Array Nat} (h0 : d0.Valid) (h2 : d2.Valid) (h4 : d4.Valid)
    (h6 : d6.Valid) (hc : complete 8 ds = true)
    (hz : checkHosts b ds d0 d2 d4 d6 z 0 b.size = true)
    (c : Chart G s b 8) (hw : Normalized w) (hp : p < 14) :
    0 ≤ ∑ t ∈ Finset.range b.size, c.P w t * (decoded (atHost z t) p 161280:ℝ) := by
  rw [checkHosts_iff] at hz
  have he := merged_positive h0 h2 h4 h6 hc c hw hp
  apply le_of_le_of_eq he
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [hz t (Nat.zero_le _) (by simpa using ht)]

end L128.Bound23.Even
#print axioms L128.Bound23.Even.paid_positive
