import Fork.Scaling
import Fork.Two
import Fork.Change

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 2500000

def Buy.coeff (s : Stamp) (b : Buy) : ℕ → Row
  | 0 => pair s b.ones b.ones
  | 1 => pair s b.ones b.diffD
  | 2 => pair s b.ones b.q
  | 3 => pair s b.ones b.marked
  | 4 => pair s b.diffD b.diffD
  | 5 => pair s b.diffD b.q
  | 6 => pair s b.diffD b.marked
  | 7 => pair s b.q b.q
  | 8 => pair s b.q b.marked
  | 9 => pair s b.marked b.marked
  | 10 => pair s b.p b.p true
  | 11 => pair s b.comp b.comp true
  | 12 => pair s b.ones b.ones true
  | 13 => pair s b.unmarked b.unmarked true
  | _ => #[]

def prepared (n : ℕ) (u : ℕ → Row) :=
  let v : Array Row := Array.ofFn (fun i : Fin n => u i)
  fun i : ℕ => v[i]?.getD #[]

theorem prepared_at (n : ℕ) (u : ℕ → Row) {i : ℕ} (hi : i<n) :
    prepared n u i=u i := by
  simp [prepared,Array.getElem?_eq_getElem,hi]

def Buy.project (b : Buy) (s : Stamp) (t : Two) :=
  let v : Array Row := Array.ofFn (fun i : Fin 14 => b.coeff s i)
  transform 14 s.n (atM t.A) (fun i => v[i]?.getD #[])

noncomputable section
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {r : ℕ → V}
variable {s : Stamp} {b : Buy} {t : Two}

theorem Buy.atomic (hs : s.test=true) (tf : TriangleFree G) (hr : s.field.matches G r)
    {z : Pole} (hz : Scales G w r b z) (i : ℕ) (hi : i<14) :
    eval s.n (s.law G w r) (prepared 14 (b.coeff s) i)=2*(b.k:ℝ)^2*z.lift i := by
  rw [prepared_at _ _ hi]
  have hi' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [coeff,Pole.lift,eval_mass hs tf hr,eval_cost hs tf hr,hz.m0,hz.m1,hz.m2,
      hz.m3,hz.c0,hz.c1,hz.c2,hz.c3] <;> ring

theorem form_vector {n : ℕ} {u v : Vec} (Q : Grid) (h : ∀ i<n,u i=v i) :
    form n u Q=form n v Q := by
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
    rw [h i (Finset.mem_range.mp hi),h j (Finset.mem_range.mp hj)]

theorem Buy.realise (bcl : Selection.Partitions.{u})
    (sc : Scope G w) (hi : density G w ≤ 59/200)
    (hs : s.test=true) (hr : s.field.matches G r) (hb : b.test=true) (ht : t.test=true) :
    0 ≤ form s.n (s.law G w r) (atM (b.project s t)) := by
  have ha := atomic hs sc.tf hr (scaling hb sc.hw G r)
  change 0 ≤ form s.n _ (atM (transform 14 s.n (atM t.A) (prepared 14 (b.coeff s))))
  rw [transform_eval,form_vector _ ha,form_square]
  exact mul_nonneg (sq_nonneg _) (Two.sound ht (side hb bcl sc hi r))

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Buy.realise
