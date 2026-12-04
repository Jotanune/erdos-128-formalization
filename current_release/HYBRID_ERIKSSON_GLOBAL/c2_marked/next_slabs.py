from slabs import *
from time import monotonic
start=monotonic()
for b,hi,lowers in [
    ("3/125","3197/10000",["317/1000","319/1000"]),
    ("243/10000","3197/10000",["317/1000","319/1000"]),
    ("61/2500","3/10",["1243/5000","29/100"]),
    ("61/2500","31/100",["3/10","61/200"]),
    ("61/2500","3197/10000",["31/100","63/200","317/1000"]),
    ("243/10000","3/10",["1243/5000","29/100"]),
]:
    if monotonic()-start>460:break
    b,hi=F(b),F(hi);active=catalog(b,hi)
    for lower in lowers:solve(b,F(lower),hi,active)

