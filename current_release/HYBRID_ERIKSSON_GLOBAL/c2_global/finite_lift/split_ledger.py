from pathlib import Path
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
P=Path(__file__).resolve().parent
def main():
    p=P/"LedgerParts243.lean";s=p.read_text(encoding="utf-8")
    if "def data : Array" in s:(P/"LedgerPartsInput.txt").write_text(s,encoding="utf-8")
    else:s=(P/"LedgerPartsInput.txt").read_text(encoding="utf-8")
    data=s.split("theorem integer_ledger")[0]+"""def wanted (j : Nat) : Prop :=
  let i : Fin 410 := ⟨j%410,Nat.mod_lt _ (by decide)⟩
  ((pair i).1+(pair i).2)*C243.denominator = C243.num i * denom
instance (j : Nat) : Decidable (wanted j) := by unfold wanted; infer_instance
end HybridFiniteLift.C243.Parts
"""
    (P/"LedgerPartsData.lean").write_text(data,encoding="utf-8")
    modules=["LedgerPartsData"];names=[]
    for i in range(0,410,82):
        m=f"LedgerSigns{i}";modules.append(m);names.append((i,82,f"signs{i}"))
        (P/(m+".lean")).write_text(f"import LedgerPartsData\nnamespace HybridFiniteLift.C243.Parts\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\ntheorem signs{i} : ∀ j : Fin 82, wanted ({i}+j.val) := by decide\nend HybridFiniteLift.C243.Parts\n",encoding="utf-8")
    t="\n".join("import "+m for m in modules[1:])+"\nimport CoverageGlue\nnamespace HybridFiniteLift.C243.Parts\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
    total=82;last=names[0][2]
    for off,sz,sub in names[1:]:
        assert off==total
        nm=f"join{off+sz}";t+=f"private theorem {nm} : ∀ j : Fin {off+sz}, wanted (0+j.val) := Catalogue.joinRange (P := wanted) 0 {off} {sz} {last} {sub}\n"
        total+=sz;last=nm
    t+=f"""theorem integer_ledger (i : Fin 410) :
    ((pair i).1+(pair i).2)*C243.denominator = C243.num i * denom := by
  have done := {last} i
  simpa only [Nat.zero_add,wanted,Nat.mod_eq_of_lt i.isLt] using done

"""
    t+="noncomputable def gram"+s.split("noncomputable def gram",1)[1]
    p.write_text(t,encoding="utf-8");(P/"ledger_modules.json").write_text(json.dumps(modules+["LedgerParts243"],indent=1),encoding="utf-8");print(modules)
if __name__=="__main__":main()

