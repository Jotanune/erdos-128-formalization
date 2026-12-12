import Projection.Ink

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
def marginala : Array ℤ := (signed 10141204801825835211973625643008 (bundleData% "data/projection/priced8/marginala.bin" 13 12172))
def marginalb : Array ℤ := (signed 10141204801825835211973625643008 (bundleData% "data/projection/priced8/marginalb.bin" 13 12172))
def gram8a : Array ℤ := (signed 10141204801825835211973625643008 (bundleData% "data/projection/priced8/gram8a.bin" 13 12172))
def gram8b : Array ℤ := (signed 10141204801825835211973625643008 (bundleData% "data/projection/priced8/gram8b.bin" 13 12172))
def buya : Array ℤ := (signed 10141204801825835211973625643008 (bundleData% "data/projection/priced8/buya.bin" 13 12172))
def buyb : Array ℤ := (signed 10141204801825835211973625643008 (bundleData% "data/projection/priced8/buyb.bin" 13 12172))
end
end L128.Bound23.Price.Projection

