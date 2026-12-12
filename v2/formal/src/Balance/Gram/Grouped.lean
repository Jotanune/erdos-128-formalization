import Balance.Gram.Hosts

namespace L128.Balance.Gram
open Host Host.Plain

def grouped (f : Nat → Int) : Int :=
  aggregate Cuts.words (fun x => aggregate ((List.range 80).map (Host.extract x)) f)

theorem flatten (ws : List Nat) (g : Nat → List Nat) (f : Nat → Int) :
    aggregate ws (fun x => aggregate (g x) f) = aggregate (ws.flatMap g) f := by
  simp only [aggregate_eq]
  induction ws with
  | nil => simp
  | cons x ws ih =>
    rw [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.map_append,List.sum_append]

theorem grouped_eq (f : Nat → Int) : grouped f = aggregate Cuts.codes f := by
  exact flatten Cuts.words (fun x => (List.range 80).map (Host.extract x)) f

def check (s n : ℕ) : Bool :=
  each n fun i => grouped (atom one three five (book7.get (s+i))) == costs (s+i)

theorem check_eq (s n : ℕ) : check s n = validate s n := by
  simp only [check,validate,grouped_eq]

end L128.Balance.Gram
#print axioms L128.Balance.Gram.check_eq
