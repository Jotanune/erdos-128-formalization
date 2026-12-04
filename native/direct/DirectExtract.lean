import Lean.Compiler.IR
import Lean.Environment

open Lean Lean.IR

/-- Only compiler-emitted IR from the archived .olean graph enters this worklist.
    The Lean / Std runtime and the two separately initialised Batteries modules
    already provide native implementations. -/
def supplied (mod : Lean.Name) : Bool :=
  [`Init,`Lean,`Std].any (·.isPrefixOf mod) ||
    mod == `Batteries.Data.Rat.Basic || mod == `Batteries.Data.Nat.Gcd

structure Work where
  done : Lean.NameSet := {}
  found : Array (Lean.Name × IR.Decl) := #[]
  stack : List (Lean.Name × Bool) := []

partial def visit (env : Environment) (n : Lean.Name) : StateT Work (Except String) Unit := do
  let st ← get
  if st.done.contains n then return
  if st.stack.any (fun p => p.1 == n) then
    -- A function can refer recursively to itself. Do not initialize a
    -- constant from a strongly connected component of the call graph.
    let segment := st.stack.takeWhile (fun p=>p.1 != n)
    if segment.any Prod.snd || (st.stack.find? (fun p => p.1 == n)).any Prod.snd then
      throw ("cyclic constant: "++toString n)
    return
  let some idx := env.getModuleIdxFor? n | throw ("no owner: "++toString n)
  let mod := env.header.moduleNames[idx.toNat]!
  if supplied mod then return
  let some d := IR.findEnvDecl env n | throw ("missing compiled IR: "++toString n)
  if let .extern .. := d then return
  if Lean.hasInitAttr env n || (Lean.getInitFnNameFor? env n).isSome then
    throw ("explicit module initializer in the checker closure: "++toString n)
  modify fun s=>{s with stack:=(n,d.params.isEmpty)::s.stack}
  for child in (IR.collectUsedDecls env d).toList do
    visit env child
  modify fun s=>{s with stack:=s.stack.tail!, done:=s.done.insert n, found:=s.found.push (mod,d)}

def main : IO Unit := do
  Lean.initSearchPath ((← IO.getEnv "LEAN_SYSROOT").get!)
  IO.println "reading archived IR"
  let owner : Lean.Name := `Main_ForestDirectCorTreeDecode
  let targets : List Lean.Name := [`SparseHalfSuite.Cuts.DirectPanels.Correlated.finalTable, `SparseHalfSuite.Cuts.DirectPanels.Correlated.clipTable]
  let (_, files) ← (Lean.importModulesCore #[{module:=owner},{module:=`Lean.Compiler.IR}]).run
  -- Import all original declarations and metadata. The link unit initializes
  -- only the runtime libraries it actually uses. Every selected user-space
  -- constant is initialized by Lean's ordinary emitter below.
  let env ← Lean.finalizeImport files #[{module:=`Init},{module:=`Batteries.Data.Rat.Basic}] {} 0 false false
  IO.println "loaded original objects"
  let walk : StateT Work (Except String) Unit := do
    for target in targets do
      visit env target
      let boxed := IR.ExplicitBoxing.mkBoxedName target
      if (IR.findEnvDecl env boxed).isSome then visit env boxed
  let (_, st) ← IO.ofExcept (walk.run {})
  let mut packed := env
  let mut listing := ""
  for (mod,d) in st.found do
    packed := IR.addDeclAux packed d
    listing := listing ++ toString mod ++ " " ++ toString d.name ++ "\n"
  let c ← IO.ofExcept (IR.emitC packed `DirectForestIR)
  IO.FS.writeFile "DirectForestIR.c" c
  IO.FS.writeFile "DirectForestIR.symbols" listing
  IO.println s!"{st.found.size} declarations"
