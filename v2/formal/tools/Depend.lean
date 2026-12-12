import Lean

/- Utility, kept separate from all proofs. Read a clean dependency
closure without running the initializers of its imported modules.
Use both the proof terms and the types, including opaque values.
Report edges over external libraries as well as local edges. -/
open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def flat (n : Name) : String :=
  ((n.toString.replace "\t" "\\x09").replace "\n" "\\x0a").replace "\r" "\\x0d"


def record (h : IO.FS.Handle)
    (names : IO.Ref (Std.HashMap Name String)) (acc : IO.Ref (Array String))
    (x m : Name) (c : ConstantInfo) (safe : String) (ds : List Name) : IO Unit := do
    let mut dict ← names.swap {}
    let mut chunks ← acc.swap #[]
    let mut keys := #[]
    for y in x :: ds do
      match dict[y]? with
      | some z => keys := keys.push z
      | none =>
        let z := flat y
        dict := dict.insert y z
        keys := keys.push z
    let row := String.intercalate "\t" (keys[0]! :: flat m :: kindOf c :: safe :: keys.toList.tail)
    chunks := chunks.push (row ++ "\n")
    if chunks.size >= 256 then
      h.putStr (String.join chunks.toList)
      chunks := #[]
    names.set dict
    acc.set chunks

def main (args : List String) : IO Unit := do
  let some root ← IO.getEnv "LEAN_SYSROOT" | throw (IO.userError "missing LEAN_SYSROOT")
  initSearchPath root
  let [inputs, destination] := args | throw (IO.userError "need a list of modules and an output path")
  let names := (← IO.FS.lines inputs).filterMap fun s=>
    if s.trim.isEmpty then none else some s.trim.toName
  let mods := Std.HashSet.ofArray names
  let env ← importModules (names.map fun x=>{module:=x}) {} (loadExts:=false)
  let mut pending : List Name := []
  let mut nLocal := 0
  let mut nRoots := 0
  let stubs ← IO.FS.Handle.mk (destination ++ ".stubs") .write
  let origins ← IO.FS.Handle.mk (destination ++ ".roots") .write
  let mut occ : Array String := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if mods.contains m then
      nLocal := nLocal+1
      for c in env.header.moduleData[i]!.constants do
        if let .axiomInfo _ := c then
          -- Lean inserts unsafe declarations for compiler specializations.
          -- Record them separately. No proof may reach even one of them.
          if !c.isUnsafe then throw (IO.userError s!"local safe axiom {c.name}")
          stubs.putStrLn (flat m ++ "\t" ++ flat c.name)
        if let .thmInfo th := c then
          let idx := env.getModuleIdxFor? c.name
          let origin := match idx with
            | none => Name.anonymous
            | some j => env.header.moduleNames[j]!
          if origin != m then
            let some (.thmInfo th') := env.find? c.name
              | throw (IO.userError s!"theorem lost during import {m} {c.name}")
            if th'.type != th.type || th'.value != th.value then
              throw (IO.userError s!"different proof under shared name {m} {origin} {c.name}")
          occ := occ.push (flat m ++ "\t" ++ flat c.name ++ "\t" ++ flat origin ++ "\n")
          pending := c.name :: pending
          nRoots := nRoots + 1
  if nLocal != names.size || nRoots == 0 then
    throw (IO.userError s!"bad closure, found {nLocal} modules and {nRoots} theorem declarations")
  let mut seen : Std.HashSet Name := {}
  stubs.flush
  origins.putStr (String.join occ.toList)
  origins.flush
  let h ← IO.FS.Handle.mk destination .write
  let rows ← IO.mkRef (#[] : Array String)
  let namesSeen ← IO.mkRef ({} : Std.HashMap Name String)
  repeat
    let x::xs := pending | break
    pending := xs
    if seen.contains x then continue
    seen := seen.insert x
    let some c := env.find? x | throw (IO.userError s!"unresolved constant {x}")
    let m := match env.getModuleIdxFor? x with
      | none => Name.anonymous
      | some i => env.header.moduleNames[i]!
    let ds := c.getUsedConstantsAsSet.toList
    let safe := if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else "safe"
    record h namesSeen rows x m c safe ds
    pending := ds ++ pending
  h.putStr (String.join (← rows.get).toList)
  h.flush
  IO.println s!"{nLocal} modules, {nRoots} theorem roots, {seen.size} reachable constants."
