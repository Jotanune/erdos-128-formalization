"""Join the three outer tests and the clipped table on every small-root event."""
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
from fractions import Fraction as F
from forest_joint_panels import BASE,PACKAGE,LOW,T
from forest_neighbour_boxes import field
from forest_neighbour_tables import compact
from forest_direct_certificates import witness
from forest_direct_packed import pack

def instantiate():
    mapping=BASE/'build/forest-direct-cor-smallroot-map.json'
    rows=json.loads(mapping.read_bytes())
    table={}
    for entry in rows:
        assert entry["module"]=="Main_ForestDirectCorTreeSmallRoot_000"
        table.setdefault(entry["event"],entry["row"])
    with ZipFile(PACKAGE) as z: all_events=json.loads(z.read("forest.json"))["events"]
    count=189;start=len(all_events)-2*count+2
    tail=((F(0),F(1)),(F(1,25),F(2,47)),(F(0),F(1)))
    stack=[((F(1,3),F(3,8)),*tail)]; tokens=[];events=[]
    for num,data in enumerate(all_events[start-1:],start):
        b=stack.pop()
        if 'split' in data:
            k=data['split'];a,c=b[k];m=(a+c)/2
            stack.extend(b[:k]+(ab,)+b[k+1:] for ab in [(a,m),(m,c)])
            tokens.append('_');continue
        region=','.join(str(q) for ab in b for q in ab)
        if num in table:tag='c@'+str(table[num])
        elif data['why']=='energia_del_lado':tag='o@'+region
        elif data['why']=='momento_puro':tag='p@'+region
        else:
            f=field(b,budget=True,threshold_band=(LOW,T))
            if f and f[0] in (1,3):tag='n@'+region+'@'+','.join(map(str,compact(f[1])))
            else:
                d=witness(b)
                if d:tag='d@'+pack(dict(box=b,witness=d))
                else:
                    from forest_direct_cor_trees import search
                    tree=search(b,12,[220])
                    if not tree:raise ValueError((num,b,data['why']))
                    tag='t@'+region+'@'+'|'.join(tree)
        tokens.append(tag);events.append([num,tag[0]])
    assert not stack and len(events)==189
    src='\n'.join(['import Main_ForestArchiveBooks','import Main_ForestArchiveInstance','import Main_ForestDirectCorTreeSmallRoot_000',
      'namespace SparseHalfSuite.Cuts.Archive.Historical','open SparseHalfSuite Forest','def lowerSlots : String := "'+'#'.join(tokens)+'"',
      'def lowerRegistry := (lowerSlots.splitOn "#").toArray.map (resolve (clipBook DirectCorTreeSmallRoot_000.tape 48 DirectCorTreeSmallRoot_000.verified))',
      'def lowerBook (event : ℕ) : Option CertifiedBox := if '+str(start)+'≤event then (lowerRegistry[event-'+str(start)+']?).join else none',
      'theorem lower_pass : lowerChecked lowerBook tape=true:=by native_decide',
      'theorem lower_root {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :',
      '    ∃ a b, readForest tape=some (a,b) ∧ a.count=189 ∧ b.count=98886 ∧',
      '      AllLeaves (fun cell _ => MixedBox (T:ℝ) cell) (forestRoot false) (a.partition (forestRoot false)) := by',
      '  obtain ⟨a,b,h,l,r⟩:=read_census counts',
      '  exact ⟨a,b,h,l,r,lower_checked lowerBook lower_pass h lo hi⟩',
      'end SparseHalfSuite.Cuts.Archive.Historical',
      '#print axioms SparseHalfSuite.Cuts.Archive.Historical.lower_pass','#print axioms SparseHalfSuite.Cuts.Archive.Historical.lower_root',''])
    receipt=dict(start_event=start,end_event=len(all_events),leaves=events,checks=dict(Counter(t for _,t in events)),
       archive_sha256=sha256(PACKAGE.read_bytes()).hexdigest(),clipped_map_sha256=sha256(mapping.read_bytes()).hexdigest(),lean_sha256=sha256(src.encode()).hexdigest())
    return src,receipt
if __name__=="__main__":
    src,rec=instantiate()
    (BASE/'lean_suite/Main_ForestArchiveLower.lean').write_bytes(src.encode())
    (BASE/'build/forest-lower-root.json').write_bytes((json.dumps(rec,indent=2)+'\n').encode())
    print(rec['checks'])
