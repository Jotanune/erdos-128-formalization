"""Resume a price-vector module if the 410-host decision crosses the wall-time limit."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from pathlib import Path
from hc_vertical_final import lean
from coverage_jobs import run,completed
P=Path(__file__).resolve().parent
def splitquote(q):
 nm=f"HCQuotes{q}";f=P/(nm+".lean");txt=f.read_text(encoding="utf-8")
 d=P/(nm+"Data.lean")
 if not d.exists():
  defs=[line for line in txt.splitlines() if line.startswith((f"def frozen{q} ",f"def completeBook{q} "))]
  assert len(defs)==2
  defs+=[f"def checkQuote{q} (j : Nat) : Prop := let h : Fin 410 := ⟨j%410,Nat.mod_lt _ (by decide)⟩; bookValue completeBook{q} h = frozen{q}.getD h.val 0",f"instance (j : Nat) : Decidable (checkQuote{q} j) := by unfold checkQuote{q}; infer_instance"]
  lean(nm+"Data",["HCVerifiedBuy"],defs)
 if not completed(nm+"Data"):run(nm+"Data")
 chunks=[(j,min(64,410-j)) for j in range(0,410,64)];names=[]
 for j,n in chunks:
  m=nm+"Block"+str(j);names.append(m)
  if completed(m):continue
  lean(m,[nm+"Data"],[f"theorem {m}_holds : ∀ i : Fin {n},checkQuote{q} ({j}+i.val) := by decide"]);run(m)
 it=names[-1]+"_holds";sz=chunks[-1][1]
 for (j,n),m in reversed(list(zip(chunks[:-1],names[:-1]))):it=f"(Catalogue.joinRange {j} {n} {sz} {m}_holds {it})";sz+=n
 lean(nm,names+["CoverageGlue"],[f"theorem numerators{q} (h : Fin 410) : bookValue completeBook{q} h = frozen{q}.getD h.val 0 := by",
  f"  have r : ∀ j : Fin 410,checkQuote{q} (0+j.val) := {it}\n  simpa only [checkQuote{q},Nat.zero_add,Nat.mod_eq_of_lt h.isLt,Fin.eta] using r h"])
 run(nm)

