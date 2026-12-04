"""Identify the two hundred-site controls with their original bank rows."""
from pathlib import Path
import json
import sys
from fractions import Fraction
from census import OUT,SP,read,sha

SRC=OUT/"lean_suite"
ARCHIVE=OUT/"build/control-extrema-models.json"
MODULE="Main_ControlExtremaWagnerData"
def arr(items):
    return "#["+",".join(map(str,items))+"]"
def adjacency(graph):
    n=len(graph["units"])
    masks=[0]*n
    for i,j in graph["edges"]:
        assert 0<=i<j<n and not ((masks[i]>>j)&1)
        masks[i]|=1<<j
        masks[j]|=1<<i
    return masks
def tables():
    g={r["name"]:r for r in read(SP/"bank.json")}
    quotient,large=g["Wagner_blowup"],g["Wagner100"]
    groups=read(SP/"r2_benchmarks.json")["Wagner100"]["groups"]
    assert sorted(j for group in groups for j in group)==list(range(100))
    assert large["units"]==[1]*100
    assert [len(v) for v in groups]==quotient["units"]
    phi=[next(i for i,group in enumerate(groups) if j in group) for j in range(100)]
    small,big=map(adjacency,[quotient,large])
    assert all(((big[i]>>j)&1)==((small[phi[i]]>>phi[j])&1) for i in range(100) for j in range(100))
    return big,phi,small,quotient["units"]
def source():
    masks,phi,small,units=tables()
    return f"""import Rigidity_ParityModel
import Main_ControlExtremaEnergy
open Finset R3Spectral
namespace SparseHalfSuite.ControlExtrema.WagnerHundred

def bits : Array Nat := {arr(masks)}
def classes : Array (Fin 8) := {arr(phi)}
def site (i : Fin 100) : Fin 8 := classes[i.val]!
def adjacency (i j : Fin 100) : Nat := if bits[i.val]!.testBit j.val then 1 else 0
def weightsSmall (i : Fin 8) : Nat := ({arr(units)} : Array Nat)[i.val]!
def edgesSmall (i j : Fin 8) : Nat := if ({arr(small)} : Array Nat)[i.val]!.testBit j.val then 1 else 0

theorem bank_classes : (∀ i j,adjacency i j=edgesSmall (site i) (site j)) ∧
    ∀ j,(∑ i:Fin 100,if site i=j then 1 else 0)=weightsSmall j := by decide +kernel

theorem reduced_value :
    beta (fun i j=>(adjacency i j:ℝ)) (weights (fun _=>1) 100) =
    beta (fun i j=>(edgesSmall i j:ℝ)) (weights weightsSmall 100) := by
  let H : M (Fin 8):=fun i j=>(edgesSmall i j:ℝ)
  let w : V (Fin 100):=weights (fun _=>1) 100
  have cap : capacities w := normalized (by decide : (∑ _i : Fin 100,(1:ℕ))=100) (by decide)
  have matrix : (fun i j=>(adjacency i j:ℝ))=(fun i j=>H (site i) (site j)) := by
    funext i j;rw [bank_classes.1 i j]
  have mass : push site w=weights weightsSmall 100 := by
    funext j
    have e:=congrArg (fun z:ℕ=>(z:ℝ)) (bank_classes.2 j)
    push_cast at e
    have term (i : Fin 100) : (if site i=j then (1:ℝ)/100 else 0)=(if site i=j then (1:ℝ) else 0)/100 := by
      by_cases h:site i=j <;> simp [h]
    simp only [push,w,weights,Nat.cast_one,Nat.cast_ofNat]
    simp_rw [term]
    simp only [div_eq_mul_inv,←sum_mul]
    exact congrArg (fun z:ℝ=>z*(100:ℝ)⁻¹) e
  rw [matrix,ParityModel.complete_pullback site H cap,mass]

end SparseHalfSuite.ControlExtrema.WagnerHundred
#print axioms SparseHalfSuite.ControlExtrema.WagnerHundred.bank_classes
#print axioms SparseHalfSuite.ControlExtrema.WagnerHundred.reduced_value
"""
def verify():
    from spherical_exact_examples import verified
    data=verified()
    assert (SRC/(MODULE+".lean")).read_text("utf8")==source()
    proof={}
    for mod in (MODULE,"Main_ControlExtremaHundreds","Main_ControlExtremaBatchCase006","Main_SphericalExactExamples"):
        r=read(SRC/"receipts"/(mod+".json"))
        assert r["source"]==sha(SRC/(mod+".lean")) and r["olean"]==sha(SRC/(mod+".olean"))
        proof[mod]={"source":r["source"],"object":r["olean"],"receipt":sha(SRC/"receipts"/(mod+".json"))}
    return dict(models={"Wagner100":{"value":"143/10000","fibres":8,"sites":100,"adjacency_entries":10000},
                        "Higman_Sims":{"value":"7/400","sites":100,"archived_example":data["graphs"]["Higman_Sims"],"source_receipt_sha256":sha(OUT/"build/spherical-exact-examples.json")}},
                sources={str(p.relative_to(SP)):sha(p) for p in (SP/"bank.json",SP/"r2_benchmarks.json")},modules=proof)
if __name__=="__main__":
    if "--source" in sys.argv:
        (SRC/(MODULE+".lean")).write_bytes(source().encode())
    else:
        d=verify()
        if "--record" in sys.argv:
            ARCHIVE.write_bytes((json.dumps(d,indent=2)+"\n").encode())
        assert d==read(ARCHIVE)
        print("Two exact hundred-site controls verified.")
