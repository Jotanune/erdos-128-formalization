"""Transcribe the archived separated-edge prices into instances of the physical reader."""
from pathlib import Path
import re
from census import OUT, SP

TRACES = re.compile(r"theorem trace(\d{3}) : checkH1 (g\d) true (true|false) (true|false) .*? (ps\d{3}) (\d+) (\d+) false=true", re.M)

def render(native=()):
    source = (SP/"lean/R4_SixDecoys.lean").read_text(encoding="utf-8")
    rows = TRACES.findall(source)
    assert len(rows) == len({row[0] for row in rows}) == 24
    files = {}
    for key, graph, corrected, plus, path, a, b in rows:
        mode = "native_decide" if key in native else "decide +kernel"
        name = "Main_PolicySeparated"+key
        files[name] = f"""import Main_PolicyDecoyGraphs
open SpectralReplay R4Six
namespace SparseHalfSuite.ReplayBounds.Separated{key}
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

theorem bill : decoyBill {graph} {plus} {corrected} {path} {a} {b}=true := by {mode}

theorem physical_cost : DecoyCost {graph} {plus} {corrected} {path} ({a}/{b}) := by
  have g:=six_graphs {graph} (by simp)
  exact decoy_cost {graph} {plus} {corrected} {path} (by decide : 0<{b}) g.size g.pair (g.symmetry _) g.valid g.spread bill
end SparseHalfSuite.ReplayBounds.Separated{key}
#print axioms SparseHalfSuite.ReplayBounds.Separated{key}.bill
#print axioms SparseHalfSuite.ReplayBounds.Separated{key}.physical_cost
"""
    return files

if __name__=="__main__":
    import sys
    for name, source in render().items():
        if not sys.argv[1:] or name[-3:] in sys.argv[1:]:
            (OUT/"lean_suite"/(name+".lean")).write_text(source, encoding="utf-8")
