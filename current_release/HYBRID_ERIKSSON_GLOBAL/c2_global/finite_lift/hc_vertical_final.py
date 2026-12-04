"""Generate all 14 kernel statements identifying physical prices and archived integer numerators."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
import json
from pathlib import Path
from hc_local_prices import incr,code,decode
P=Path(__file__).resolve().parent
def lean(m,imports,body):
 (P/(m+".lean")).write_text("\n".join(["import "+n for n in imports]+["namespace HybridFiniteLift.HC.Vertical","set_option maxHeartbeats 0","set_option maxRecDepth 200000","set_option exponentiation.threshold 2048"]+body+["end HybridFiniteLift.HC.Vertical"])+"\n",encoding="utf-8")
def cases(vs):
 o="(fun i : Fin 0 => Fin.elim0 i)"
 for v in reversed(vs):o=f"(Fin.cases {v} {o})"
 return o
def sumrows(xs,ys):
 xs=xs[:];out=[]
 for y in ys:
  incr(xs,y);out.append(xs[0] if xs else 0);xs=xs[1:]
 return out+xs
def bank(cs):
 out=[[],[],[]]
 for c in reversed(cs):out=[sumrows(x,y) for x,y in zip(c,out)]
 return out
def counts(z):return "⟨"+",".join(code(x) for x in z)+"⟩"
def main():
 data=json.loads((P/"hc_local_slices.json").read_bytes());orig=json.loads((P/"hc243_permutation_counts.json").read_bytes())
 inputs=[(s,min(20,410-s)) for s in range(0,410,20)]
 ins=[f"HCInput{s}N{n}" for s,n in inputs]
 q="ok"+ins[-1];size=inputs[-1][1]
 for (s,n),m in reversed(list(zip(inputs[:-1],ins[:-1]))):q=f"(Catalogue.joinRange {s} {n} {size} ok{m} {q})";size+=n
 lean("HCInputComplete",["CoverageGlue"]+ins,["theorem physicalInput : ∀ h : Fin 410,inputOK h.val := by simpa only [Nat.zero_add] using "+q])
 zeroHead="namespace HybridFiniteLift.HC.Vertical"
 for a in range(8):
  body=[]
  for q in range(14):
   body.append(f"def tilesA{a}q{q} : (b : Fin 7) → Tile program{q} {a} b := "+cases([f"tile{7*a+b}q{q}" for b in range(7)]))
   z=bank([data[7*a+b][q][2] for b in range(7)])
   body.append(f"def accountA{a}q{q} : Counts := {counts(z)}")
   body.append(f"theorem auditA{a}q{q} : banking (List.ofFn (fun b : Fin 7 => (tilesA{a}q{q} b).payment.data)) = accountA{a}q{q} := by decide")
  lean(f"HCPurchaseWall{a}",[f"HCProducts{7*a+b}" for b in range(7)],body)
 for q in range(14):
  subs=[bank([data[7*a+b][q][2] for b in range(7)]) for a in range(8)]
  z=bank(subs);integers=[320000*c-29851*m+289664*s for m,c,s in orig["primitives"][q]]
  assert [320000*decode(z[2],h)-29851*decode(z[0],h)+289664*(2*decode(z[1],h)-decode(z[0],h)) for h in range(410)]==integers
  arr="#["+",".join(map(str,integers))+"]"
  nm=f"HCRecordedPrices{q}";body=[f"def frozen{q} : Array Int := {arr}",f"def completeBook{q} : Counts := {counts(z)}",
     f"def fullBoard{q} : (a : Positions) → (b : Fin 7) → Tile program{q} a b := "+cases([f"tilesA{a}q{q}" for a in range(8)]),
     f"def subBooks{q} : Array Counts := #["+ ",".join(f"accountA{a}q{q}" for a in range(8))+"]",
     f"theorem subBooks{q}_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard{q} a b).payment.data)) = subBooks{q}.getD a.val emptyBook := by",
     "  fin_cases a"+"".join(f"\n  · exact auditA{a}q{q}" for a in range(8)),
     f"theorem bookkeeping{q} : boardBook program{q} fullBoard{q} = completeBook{q} := by",
     f"  unfold boardBook\n  simp only [subBooks{q}_exact]\n  decide",
     f"theorem numerators{q} : ∀ h : Fin 410,bookValue completeBook{q} h = frozen{q}.getD h.val 0 := by decide",
     f"theorem charged{q} (h : Fin 410) : orbit8 (host hc{q} threshold cap) (Catalogue.representative h) = ((frozen{q}.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by",
     f"  rw [exact_price hc{q} _ program{q}.member]\n  have he := board_value program{q} fullBoard{q} h (physicalInput h)\n  rw [bookkeeping{q},numerators{q}] at he\n  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he"]
  lean(nm,[f"HCPurchaseWall{a}" for a in range(8)]+["HCInputComplete"],body)
  with (P/(nm+".lean")).open("a",encoding="utf-8") as f:f.write(f"#print axioms HybridFiniteLift.HC.Vertical.charged{q}\n")
 print("14 x 410 price statements emitted")
if __name__=="__main__":main()


