import Colours.Orders
import Colours.Factor
import Colours.Physical

namespace L128.Colours.Data
open L128.Host

def cache (v : View) : View :=
  let c:=Array.ofFn v.col
  let d:=Array.ofFn fun i=>Array.ofFn (v.adj i)
  ⟨fun i=>c.getD i.val 0,fun i j=>(d.getD i.val #[]).getD j.val false⟩

theorem cache_eq (v : View) : cache v=v := by
  have H (i:Fin 6) : (Array.ofFn v.col).getD i.val 0=v.col i := by
    simp [Array.getD,i.isLt]
  have F (i j:Fin 6) :
      ((Array.ofFn (fun x=>Array.ofFn (v.adj x))).getD i.val #[]).getD j.val false=v.adj i j := by
    simp [Array.getD,i.isLt,j.isLt]
  unfold cache
  simp only [H,F]


def quickGroup (q : Bill) (v : View) (j : Fin 6) : Due :=
  collect positions (fun x=>if asMap 5 x 0=j then
     let c:=cache (v.order (asMap 5 x) id)
     collect colours (fun y=>q ⟨fun i=>asMap 2 y (c.col i),c.adj⟩) else 0)

def quickScore (v : View) : ℤ :=
  let c:=cache v
  total fun j=>(quickGroup (expense witness.weighted) c j).top

theorem quick_eq (v : View) : quickScore v=testView positions colours (expense witness.weighted) v := by
  simp only [quickScore,testView,quickGroup,group,cache_eq]
  rfl

def checkPart (start n : ℕ) := each n fun i=>
  decide (quickScore (seedView representatives (start+i)) < 0)

def Confirmed (start n : ℕ) := Ready representatives (expense witness.weighted) start n

theorem confirm {start n : ℕ} (h : checkPart start n=true) : Confirmed start n := by
  apply accept_signs all_orders all_names
  simpa only [checkPart,accepted,quick_eq] using h

theorem gathered {start a b : ℕ} (h : Confirmed start a) (g : Confirmed (start+a) b) :
    Confirmed start (a+b) := append_ready h g

theorem orbit_check : covered representatives assign=true := by native_decide

end L128.Colours.Data
#print axioms L128.Colours.Data.confirm
#print axioms L128.Colours.Data.orbit_check
