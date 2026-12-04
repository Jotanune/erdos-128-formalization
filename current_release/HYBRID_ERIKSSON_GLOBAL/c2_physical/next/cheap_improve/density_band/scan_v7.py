"""Floating discovery for the threshold; all promoted bounds go through both exact verifiers."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import math,sys
from fractions import Fraction as Q
import gate_v7 as g
g.x0=.4;g.H=.5;g.I0=.04;g.F=lambda n,d=1:n/d;g.upper_root=math.sqrt
T=float(Q(sys.argv[1]));I=float(Q(sys.argv[2]))
lo=float(Q(sys.argv[3]));il=float(Q(sys.argv[4]))
for hi in map(lambda a:float(Q(a)),sys.argv[5:]):
    worst=[(1,0,0)]
    for ix in range(300):
        x=.375+.055*ix/300
        for iz in range(41):
            f=iz/40;z=g.calc(T,I,hi,x,x,f,f,il=il,rho_lo=lo)
            if z and z["gap"]<worst[0][0]:worst=[(z["gap"],x,f)]
    print(T,I,hi,worst)





