"""Treat nonnegative density moments as feasibility constraints in the minimax discovery program."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
p=Path(__file__).with_name("slabs.py")
s=p.read_text("utf8")
a="    A=sparse.csr_matrix(ar/sc[:,None])"
new='''    conditioning=np.array([128 if label[0].startswith(("HQ4_","S4P_")) else 1 for label in labels]) if hard_gram else 1
    sc=sc/conditioning
    A=sparse.csr_matrix(ar/sc[:,None])'''
if new not in s:
    assert s.count(a)==1
    s=s.replace(a,new).replace('not lab[0].startswith("gram_")','not lab[0].startswith(("gram_","HQ4_","S4P_"))')
    p.write_text(s,"utf8")

