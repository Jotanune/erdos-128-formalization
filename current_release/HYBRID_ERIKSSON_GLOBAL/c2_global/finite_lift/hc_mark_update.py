from pathlib import Path
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
p=P/"HCConcrete.lean"; s=p.read_text(encoding="utf-8")
s=s.replace("def mark {V", """def pairBit (i j : Nat) := i*(12-i-1)/2+(j-i-1)

def expectedEdge (q : Recipe) (i j : Fin 6) : Bool := q.rootCode.testBit (pairBit i.val j.val)

def mark {V""").replace("  Grams.packedAdj (induced G r) == q.rootCode","  decide (∀ i j : Fin 6, i < j → G.edge (r i) (r j) = expectedEdge q i j)")
p.write_text(s,encoding="utf-8")
p=P/"HCHostZero.lean";s=p.read_text(encoding="utf-8").replace(" : q.rootCode ≠ 0 :=", " : ∃ i j : Fin 6, i<j ∧ expectedEdge q i j = true :=")
i=s.index("    have e :");j=s.index("  simp [rawTotal",i)
s=s[:i]+"""    obtain ⟨i,j,hij,he⟩ := positive_code q h
    apply decide_eq_false
    intro m
    have e := m i j hij
    rw [concrete_empty,he] at e
    contradiction
"""+s[j:];p.write_text(s,encoding="utf-8")

