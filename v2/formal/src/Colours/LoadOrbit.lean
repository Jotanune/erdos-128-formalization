import Colours.Atlas
import Even.Binary

namespace L128.Colours.Data
open Lean Elab Term L128.Host
open L128.Bound23.Even (wordExpr)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

elab "orbitData% " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  unless b.size == 38*729*16 do throwError "Incomplete set of colourings"
  return wordExpr b 0 (38*729) 16 32

end L128.Colours.Data
