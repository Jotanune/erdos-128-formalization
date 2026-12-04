"""Build the finite colour tables from the exact published graph list and archived witnesses."""
import json
from pathlib import Path
from third_catalogue import SUITE, graphs, member
from hashlib import sha256

def fs(vertices):
    return "{" + ",".join(map(str,vertices)) + "}"

def render():
    catalogue=graphs()
    records=json.loads(member("boundary_kernel_colours_r15_result.json"))["records"]
    outputs={}
    for row in records:
        if row["removed_pattern_indices"] or row["certified_colours"]>3:
            continue
        n=row["H"]
        adj, pats=catalogue[n]
        by_colour=[[] for _ in range(3)]
        for idx,p in enumerate(pats):
            by_colour[row["colours"][str(idx)]].append(fs(p))
        name=f"Rigidity_OccurrenceTable{n:02}"
        grp=f"Table{n:02}"
        adj_source="!["+ ",".join(map(fs,adj))+"]"
        family_source="!["+ ",\n  ".join(fs(c) if c else "∅" for c in by_colour)+"]"
        outputs[name]=f"""import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.{grp}

def neighbours : Fin 12→Pattern12 := {adj_source}
def families : Fin 3→Finset Pattern12 := {family_source}
theorem verified : ColourTableValid neighbours families := by native_decide

end SparseHalfSuite.Graphon.{grp}
#print axioms SparseHalfSuite.Graphon.{grp}.verified
"""
    return outputs

if __name__=="__main__":
    import sys
    for name,src in render().items():
        if not sys.argv[1:] or name in sys.argv[1:]:
            path=SUITE/"lean_suite"/(name+".lean")
            path.write_text(src,encoding="utf-8",newline="\n")
            print(name,sha256(path.read_bytes()).hexdigest())
