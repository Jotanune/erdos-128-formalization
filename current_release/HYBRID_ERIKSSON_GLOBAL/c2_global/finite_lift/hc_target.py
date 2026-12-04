from pathlib import Path
import os,json,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/"sources"/"second"/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
from itertools import combinations
def main():
 d=json.loads((P/"hc243_permutation_counts.json").read_bytes()); gs=gen_tf_graphs_up_to(8)
 for k,name in enumerate(d["names"]):
  H=gs[6][1][int(name.split("_")[1])]; deg=sorted(map(sum,H))
  hs=[j for j,h in enumerate(gs[8][1]) if sorted(map(sum,h))==[0,0]+deg and d["primitives"][k][j][0]]
  print(k,deg,[(j,d["primitives"][k][j]) for j in hs])
if __name__=="__main__":main()

