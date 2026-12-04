from pathlib import Path
import os,json,sys,itertools
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/"sources"/"second"/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
def main():
 t=gen_tf_graphs_up_to(8);raw=json.loads((P/"hc243_permutation_counts.json").read_bytes());rs=[t[6][1][int(q.split("_")[1])] for q in raw["names"]]
 for n in [3,4,5]:
  ed=list(itertools.combinations(range(n),2)); key=lambda H,p:sum(H[p[i]][p[j]]<<l for l,(i,j) in enumerate(ed))
  lut={key(g,p):k for k,g in enumerate(t[n][1]) for p in itertools.permutations(range(n))}
  def classes(H):return {lut[key(H,p)] for p in itertools.combinations(range(len(H)),n)}
  r=list(map(classes,rs));h=list(map(classes,t[8][1]))
  killed=[(k,j) for k,v in enumerate(r) for j,u in enumerate(h) if not v<=u];assert all(raw["primitives"][k][j][0]==0 for k,j in killed)
  print(n,len(killed),len(set(k for k,j in killed if j==27)))
if __name__=="__main__":main()

