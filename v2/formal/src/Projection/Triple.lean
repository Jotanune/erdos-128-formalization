import Projection.Reader
import Projection.Sites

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
def frame730 := (bundleData% "data/projection/design730.bin" 12 120).toList
def rootT : Array ℕ := bundleData% "data/projection/rootT.bin" 11 52026
def cellsT : Array ℕ := bundleData% "data/projection/cellT.bin" 360 12172
def pivotT (i d : ℕ) :=
  rootT[(cellsT[i]?.getD 0 >>> (24*link d))%16777216]?.getD 0
def checkT := charted 7 book7 h10 frame730 pivotT
def traceT := Located 7 book7 h10 frame730 pivotT
end
end L128.Bound23.Price.Projection

