"""Re-elaborate the public conclusions in a separate directory against pinned imports."""
from pathlib import Path
import json,re,sys
import lean_legacy_replay as replay
from forest_native_build import digest

DESK=replay.SUITE/"build/public-theorem-replay"
PAPERS={
 "main":["Main_DensityWindowComplete","Main_VegaDegreeCriterion","Main_RegionalUnconditional","Main_HistoricalAtomFibre","Main_HistoricalCheapComplete","Main_SphericalExactExamples","Main_WitnessSiteComplete","Main_ColoredPhysicalClosure","Main_CensusBatches","Main_CenteredCensusBook","Main_WindowControlsComplete","Main_WindowControlsFixedOptimum","Main_ControlExtremaBookOrdinary","Main_ControlExtremaHundreds","Main_ControlIntervalsComplete","Main_RepairedPhysicalConclusion","Main_BipartiteGramRank"],
 "cayley":["Cayley_Theorem"],
 "rigidity":["Rigidity_GraphonRepresentatives","Rigidity_GraphonSameWindow","Rigidity_SharpDeletion"],
 "inertia":["Inertia_Theorem","Inertia_Width","Inertia_SparseBalanceLaw"],
}
def checked(build=False):
    old=replay.WORK
    try:
        replay.WORK=DESK
        rows={}
        for paper,names in PAPERS.items():
            for n in names:
                if build:replay.reproduce(n)
                assert replay.certificate(n,replay.inputs(n)),n
                leaf=DESK/(n+".independent.json")
                raw=json.loads(leaf.read_bytes())
                log=json.loads((DESK/(n+".log.json")).read_bytes())
                rows[n]=dict(paper=paper,source=raw["source"],object=raw["object"],receipt=digest(leaf),seconds=log["seconds"],
                    imported_objects=raw["imports"],declarations=re.findall(r"^#print axioms ([\w.]+)$",(DESK/(n+".lean")).read_text("utf8"),re.M))
                assert rows[n]["declarations"]
        return rows
    finally:
        replay.WORK=old
if __name__=="__main__":
    d=checked(build=True)
    (DESK/"index.json").write_bytes((json.dumps(d,indent=2)+"\n").encode())
    print(len(d),"theorem modules reproduced")
