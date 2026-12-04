from pathlib import Path
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
P=Path(__file__).resolve().parent
def main():
    core=(P/"CatalogueCore.lean").read_text(encoding="utf-8")
    main=core.split("  let c := src.getD i.val 0",1)[1].split("\ndef matrixValid",1)[0].strip("\n")
    main="  let c := src.getD i.val 0\n"+main
    main=main.replace("  obtain ⟨program,hp⟩ := tables i","  let program := tables i\n  have hp := valid i")
    main=main.replace("  obtain ⟨hz,hl,hr,he⟩ := hp s allowed","  have ok := hp s allowed\n  have hz := ok.1\n  have hl := ok.2.1\n  have hr := ok.2.2.1\n  have he := ok.2.2.2")
    head="""import Coverage243
namespace HybridFiniteLift.Catalogue
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

structure Pick (n : Nat) (src : Array Nat) (g : TFGraph (Fin n)) where
  index : Fin src.size
  perm : Equiv.Perm (Fin n)
  matched : ∀ a b, g.edge a b = raw n (src.getD index.val 0) (perm a) (perm b)

def stepPick {n : Nat} {src dst : Array Nat} (g : TFGraph (Fin (n+1)))
    (base : Pick n src (induced g Fin.castSucc)) (tables : Fin src.size → Array Nat)
    (valid : ∀ i, bankOK n (src.getD i.val 0) dst (tables i)) : Pick (n+1) dst g := by
  obtain ⟨i,p,hg⟩ := base
"""
    rec="""
def pick0 (g : TFGraph (Fin 0)) : Pick 0 hosts0 g :=
  ⟨⟨0,by decide⟩,Equiv.refl _,fun i => Fin.elim0 i⟩

"""
    for n in range(8):
        rec+=f"def pick{n+1} (g : TFGraph (Fin {n+1})) : Pick {n+1} hosts{n+1} g :=\n  stepPick g (pick{n} (induced g Fin.castSucc)) (fun i => programs{n}.getD i.val #[]) (fun i => tables{n} i)\n\n"
    tail="""def executableWitness (g : TFGraph Positions) : CatalogueWitness representative g :=
  let z := pick8 g
  ⟨⟨z.index.val,z.index.isLt⟩,z.perm,graph_ext z.matched⟩

def classify (g : TFGraph Positions) : Fin 410 := (executableWitness g).index

theorem finite_certificate_executable {V : Type*} [Fintype V] (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (one : ∑ v, w v = 1) (g : TFGraph V)
    (row : TFGraph Positions → ℝ)
    (priced : ∀ h, orbit8 row (representative h) = C243.price h) :
    expectation Positions w (fun x => row (induced g x)) < 0 :=
  C243.finite_certificate w hw one g representative executableWitness row priced

end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.executableWitness
#print axioms HybridFiniteLift.Catalogue.finite_certificate_executable
"""
    (P/"ExecutableCatalogue243.lean").write_text(head+main+"\n"+rec+tail,encoding="utf-8")
if __name__=="__main__":main()

