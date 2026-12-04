from common2 import *
import trial,halfcut
from localcuts import table
from replay import generated
ee=table();gr=loadp("gram.pkl.gz");rr=locread("fullH_dual.json");allnew=generated(rr,F(151,500),F(3197,10000));tot=0
for r in rr:
    k=r['family']
    if k.startswith('cut_') and ',' not in k:
        _,h,s=k.split('_');h=int(h);E=ee[h].astype(np.int64);t=np.asarray(gr[6,h].sum(axis=1)).ravel().astype(np.int64)
        _,v,d=trial.cutrow(h,s,E,t,E.sum(axis=1))
        old=allnew[k][0];bad=np.sum(v!=old);tot+=bad;print(h,'active cut int32 vs int64',bad,max(abs(v-old)))
print('total',tot)

