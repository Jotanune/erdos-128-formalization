import Cache.Hashing
open System Lean Cache IO Hashing

structure Source where
  name : String
  source : String
  deriving FromJson

structure Seed where
  moduleName : String
  value : UInt64
  deriving FromJson

/-- Apply the upstream cache hashing rule to a topological slice.  Validate each direct
import with Lean's own parser before using its previously computed content key. -/
def main (args : List String) : IO Unit := CacheM.run do
  let root ← getRootHash
  let previous ← IO.FS.readFile args[0]!
  let inputs ← IO.FS.readFile args[1]!
  let mut result : Std.HashMap Name UInt64 := {}
  for row in previous.splitOn "\n" do
    unless row.isEmpty do
      let x ← IO.ofExcept (Json.parse row >>= fromJson? (α := Seed))
      result := result.insert x.moduleName.toName x.value
  for row in inputs.splitOn "\n" do
    unless row.isEmpty do
      let x ← IO.ofExcept (Json.parse row >>= fromJson? (α := Source))
      let name := x.name.toName
      let path := (mkFilePath (name.components.map toString)).withExtension "lean"
      let parsed ← Lean.parseImports' x.source path.toString
      let mut ids := #[]
      let mut direct := #[]
      for imp in parsed.imports do
        if isPartOfMathlibCache imp.module then
          let some h := result[imp.module]? | throw (IO.userError ("missing "++imp.module.toString++" before "++x.name))
          ids := ids.push h
          direct := direct.push imp.module.toString
      let h := hash (root :: hash path.components :: hashFileContents x.source :: ids.toList)
      result := result.insert name h
      IO.println (Json.compress (Json.mkObj [("name",toJson x.name),("hash",toJson h),("archive",toJson h.asLTar),("imports",toJson direct)]))

