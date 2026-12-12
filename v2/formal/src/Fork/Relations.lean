import Fork.Basis

namespace L128.Bound23.Price.Fork
open Host
set_option maxHeartbeats 2500000

def e14 := unit 14
def vanish (w : ℤ) (i j k l : ℕ) : List Outer :=
  [⟨w,e14 i,e14 j⟩,⟨-w,e14 k,e14 l⟩]

def relation (w : ℤ) : ℕ → List Outer
  | 0 => vanish w 1 1 0 4
  | 1 => vanish w 1 2 0 5
  | 2 => vanish w 1 3 0 6
  | 3 => vanish w 2 2 0 7
  | 4 => vanish w 2 3 0 8
  | 5 => vanish w 2 4 1 5
  | 6 => vanish w 2 5 1 7
  | 7 => vanish w 2 6 1 8
  | 8 => vanish w 3 3 0 9
  | 9 => vanish w 3 4 1 6
  | 10 => vanish w 3 5 1 8
  | 11 => vanish w 3 6 1 9
  | 12 => vanish w 3 7 2 8
  | 13 => vanish w 3 8 2 9
  | 14 => vanish w 5 5 4 7
  | 15 => vanish w 5 6 4 8
  | 16 => vanish w 6 6 4 9
  | 17 => vanish w 6 7 5 8
  | 18 => vanish w 6 8 5 9
  | 19 => vanish w 8 8 7 9
  | _ => []

structure Relation where
  w : ℤ
  i : ℕ

def Relation.list (x : Relation) := relation x.w x.i

theorem relation_zero (z : Pole) (x : Relation) :
    price 14 z.lift x.list = 0 := by
  unfold Relation.list
  generalize x.w=w
  generalize x.i=i
  unfold relation
  split <;>
    simp (disch := decide) only [price,vanish,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Outer.evalAt,e14,eval_unit,Pole.lift,Int.cast_neg] <;> ring

theorem price_join (n : ℕ) (f : Vec) {α : Type*} (p : α → List Outer) (xs : List α)
    (h : ∀ x, 0 ≤ price n f (p x)) : 0 ≤ price n f (xs.flatMap p) := by
  induction xs with
  | nil => simp [price]
  | cons x xs ih => rw [List.flatMap_cons,price_append]; exact add_nonneg (h x) ih

theorem relations_nonneg (z : Pole) (xs : List Relation) :
    0 ≤ price 14 z.lift (xs.flatMap Relation.list) :=
  price_join _ _ _ _ (fun x => le_of_eq (relation_zero z x).symm)

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.relations_nonneg
