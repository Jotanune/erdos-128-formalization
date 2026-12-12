import Projection.UnitSlot
import Projection.DirectoryC

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false

structure Endpoints where
  x : ℕ
  y : ℕ
  e : Bool
  deriving DecidableEq

namespace Endpoints
def code (p : Endpoints) := p.x+32*p.y+1024*p.e.toNat
def decode (z : ℕ) : Endpoints := ⟨z%32,(z/32)%32,decide (z≥1024)⟩
def order (z : Endpoints) : Endpoints := ⟨min z.x z.y,max z.x z.y,z.e⟩
def swap (z : Endpoints) : Endpoints := ⟨z.y,z.x,z.e⟩

theorem read_tags :
    (each 32 fun x=>each 32 fun y=>each 2 fun e=>
      let z:Endpoints:=⟨x,y,decide (e=1)⟩
      decide (decode (tagC z.code)=z.order))=true := by native_decide

theorem sorted {z : Endpoints} (h : z.x<32) (k : z.y<32) :
    decode (tagC z.code)=z ∨ decode (tagC z.code)=z.swap := by
  have H:=read_tags
  simp only [each_iff,decide_eq_true_eq] at H
  have eq:decode (tagC z.code)=z.order := by
    rcases z with ⟨x,y,b⟩
    cases b
    · exact H x h y k 0 (by decide)
    · exact H x h y k 1 (by decide)
  rw [eq]
  rcases le_total z.x z.y with hp|hp
  · left; simp [order,min_eq_left hp,max_eq_right hp]
  · right; simp [order,swap,min_eq_right hp,max_eq_left hp]
end Endpoints

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Endpoints.read_tags
#print axioms L128.Bound23.Price.Projection.Endpoints.sorted
