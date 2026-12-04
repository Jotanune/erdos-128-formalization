import os
for q in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[q]='1'
from residue_separation import *
def main():
    report={}
    for path in sorted(work.glob('residue_star_'+(sys.argv[1] if len(sys.argv)>1 else 'c6')+'*.json')):
        data=json.loads(path.read_bytes());out={}
        if 'tag' not in data:continue
        for row in data['exact']:
            ti=row['root'];ms=masks(TYPES[ti]);u,v=row['edge'];k=row['site'];w=row['v']
            g=((ms>>u)&1)-((ms>>v)&1);z=(g==0)*(2*((ms>>k)&1)-1)
            for sg in (g+z,g-z):
                name=f'RC4_{ti}_MC_'+''.join('+' if i==1 else '-' for i in sg)+'_'+'.'.join(map(str,w))
                out[name]=min(F(row['new']),out.get(name,0))
        report[data['tag']]=sorted(out,key=out.get)
    (work/('residue_RC4_'+(sys.argv[1]+'_' if len(sys.argv)>1 else '')+'directions.json')).write_text(json.dumps(report,indent=2)+'\n','utf8')
    print({k:len(v) for k,v in report.items()})
if __name__=='__main__':main()

