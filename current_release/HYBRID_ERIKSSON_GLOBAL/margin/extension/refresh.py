"""Rebuild direct witnesses for the actual archived rectangles at a candidate floor.
Each returned candidate has passed the generator's exact rational energy tests; this is a pilot until Lean replay.
"""
from direct_test import *
import sys,time
sys.path.insert(0,str(suite/'tools'))
import forest_direct_data as geometry
import forest_direct_certificates as cert
def run(key,L,limit):
    t=bands[key];geometry.LOW=t;cert.LOW=t
    start=time.monotonic(); selected=list(parsed());idx=[0,len(selected)-1]
    result= json.loads((here/'direct_test.json').read_bytes());record=result['extreme'][key][1]
    idx+=[j for j,(book,id,*_) in enumerate(selected) if book==record['module'] and id==record['index']]
    others=list(range(0,len(selected),max(1,len(selected)//L)));idx=list(dict.fromkeys(idx+others))[:L]
    done=[];worked=0;worst=None
    for j in idx:
        name,sub,flat,oldr,target=selected[j];box=tuple(zip(flat[::2],flat[1::2]))
        w=cert.witness(box);ans={'module':name,'id':sub,'box':box,'found':bool(w)}
        if w:
            assert w['other'][-1]==t and cert.checks(w,w['n'])
            ans['pieces']=w['n'];worked+=1
            if len(done)<3:ans['witness']=w
        done.append(ans)
        if time.monotonic()-start>limit:break
    path=here/f'pilot_{key}.json'
    path.write_text(json.dumps({'band':[t,T],'records':done,'passed_exact_generator':worked,'tested':len(done),'total_requested':len(idx),'seconds':round(time.monotonic()-start,3)},default=str,indent=1))
    print(key,len(done),worked,round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))

