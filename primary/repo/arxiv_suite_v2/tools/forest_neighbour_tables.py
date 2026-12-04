"""Translate rational enclosure witnesses into checked nominal neighbourhood receipts."""
import hashlib
import json
from fractions import Fraction as F
from forest_guard_boxes import BASE
from forest_neighbour_boxes import field
from forest_guard_tables import rational

def accepted(a):
    if len(a)==2:
        c,r=a
        return (c>=0 and r<0) or r<-(c*c)/16
    c,r,n,v,s,h,d,m,q,u,g=a
    price=(v+max(0,s)*n)/h/d
    return (q<=n or (8*n+c>=0 and r<=4*n*n+c*n)) and h>0 and d>0 and u>=0 and price<m-q*u and q*price<g

def compact(values):
    signs=(-1,1) if len(values)==2 else (-1,1,1,1,1,-1,-1,-1,1,1,-1)
    for bits in (28,44,64):
        scale=1<<bits
        out=[F(-s*((-s*v*scale).__floor__()),scale) for s,v in zip(signs,values)]
        if len(values)==11 and out[2]<out[8] and 8*out[2]+out[0]>0:
            while out[1]>4*out[2]**2+out[0]*out[2] and out[2]<out[8]:
                out[2]+=F(1,scale)
                if out[2]-values[2]>F(1024,scale):break
        if accepted(out):
            return out
    assert accepted(values)
    return values

def rational_lit(x):
    return "("+str(x)+")" if x<0 or x.denominator!=1 else str(x)

def build_row(row, threshold_band=None):
    box=tuple((F(a),F(b)) for a,b in row["box"])
    tag,values=field(box,budget=True,threshold_band=threshold_band)
    assert tag==row["guard"] and tag in (1,3)
    v=compact(values)
    rec="⟨"+", ".join(rational_lit(q) for edge in box for q in edge)+"⟩"
    q=list(map(rational_lit,v))
    wit=".quadratic "+" ".join(q) if tag==1 else ".marked ⟨"+", ".join(q)+"⟩"
    return "  ("+rec+", "+wit+")"

def generate(write, limit=None, band=False):
    threshold_band=(F(49,2000)-F(1,2**40),F(49,2000)) if band else None
    prefix="ForestNeighbourBand" if band else "ForestNeighbour"
    check="bandCheck a.1 a.2" if band else "recordCheck a.1 (49/2000) a.2"
    reader="Main_ForestNeighbourBandCheck" if band else "Main_ForestNeighbourRecord" 
    data=json.loads((BASE/"build/forest-neighbour-groups.json").read_bytes())
    all_rows=[];records={}
    for offset in range(0,len(data["groups"]),64):
        if limit is not None and offset>=limit:break
        chunk=data["groups"][offset:offset+64]
        name=f"Main_{prefix}Rows{offset//64:02d}"
        ns=f"SparseHalfSuite.{prefix}Rows{offset//64:02d}"
        lines=["import "+reader,"namespace "+ns,"open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.NeighbourExpressions",
               "set_option maxRecDepth 8192","set_option maxHeartbeats 1500000",""]
        names=[]
        for k in range(0,len(chunk),2):
            stem=f"rows{offset+k:04d}";sub=chunk[k:k+2]
            lines+=["def "+stem+" : List (OuterRecord × Witness) := [",",\n".join(build_row(g,threshold_band) for g in sub)+"]",
                    "theorem "+stem+"_exclude : "+stem+".all (fun a=>"+check+")=true := by decide +kernel",""]
            names.append(ns+"."+stem+"_exclude");all_rows.append(ns.split(".")[-1]+"."+stem)
        lines+=["end "+ns]+["#print axioms "+s for s in names]
        body=("\n".join(lines)+"\n").encode()
        target=BASE/"lean_suite"/(name+".lean")
        if write and (not target.is_file() or target.read_bytes()!=body):target.write_bytes(body)
        assert target.read_bytes()==body
        records[name]=dict(source_sha256=hashlib.sha256(body).hexdigest(),offset=offset,count=len(chunk),declarations=names)
    if limit is not None:return records
    ns="SparseHalfSuite."+prefix+"Accepted"
    lines=["import "+m for m in records]+["namespace "+ns,"open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.NeighbourExpressions SparseHalfSuite.Forest","set_option maxRecDepth 8192",""]
    groups=[]
    for i in range(0,len(all_rows),32):
        name=f'block{i//32:02d}';sub=all_rows[i:i+32];groups.append(name)
        lines += ['def '+name+' : List (OuterRecord × Witness) := '+ ' ++ '.join(sub),
                  'theorem '+name+'_exclude : '+name+'.all (fun a=>'+check+')=true := by',
                  '  simp only ['+name+',List.all_append,'+','.join(s+'_exclude' for s in sub)+',Bool.and_self]','']
    all_rows=groups
    lines +=  [
        "def records : List (OuterRecord × Witness) :=\n  "+" ++\n  ".join(all_rows),
        "theorem all_excluded : records.all (fun a=>"+check+")=true := by",
        "  simp only [records,List.all_append,"+",\n    ".join(n+"_exclude" for n in all_rows)+",Bool.and_self]","",
        "theorem physical_exclusion (b : OuterRecord) (w : Witness) (member : (b,w)∈records) {x z i L : ℝ}",
        "    (hit : InBox (coord4 x z i L) b.box) (phys : ForestOuter (49/2000) x z i L) : ¬NeighbourOuter (49/2000) x z i L := by",
        "  simpa only [Rat.cast_div,Rat.cast_ofNat] using record_sound b (49/2000) w ((List.all_eq_true.mp all_excluded) (b,w) member) hit (by simpa only [Rat.cast_div,Rat.cast_ofNat] using phys)","",
        "end "+ns,"#print axioms "+ns+".all_excluded","#print axioms "+ns+".physical_exclusion"]+["#print axioms "+ns+"."+s+"_exclude" for s in groups]
    body=("\n".join(lines)+"\n").encode()
    if band:
        old="(hit : InBox (coord4 x z i L) b.box) (phys : ForestOuter (49/2000) x z i L) : ¬NeighbourOuter (49/2000) x z i L := by"
        new="{T : ℚ} (tv : bandBottom≤T) (vu : T≤bandTop) (hit : InBox (coord4 x z i L) b.box) (phys : ForestOuter T x z i L) : ¬NeighbourOuter T x z i L := by"
        assert old.encode() in body
        body=body.replace(old.encode(),new.encode())
        old="simpa only [Rat.cast_div,Rat.cast_ofNat] using record_sound b (49/2000) w ((List.all_eq_true.mp all_excluded) (b,w) member) hit (by simpa only [Rat.cast_div,Rat.cast_ofNat] using phys)"
        new="exact neighbour_band_sound b T w tv vu ((List.all_eq_true.mp all_excluded) (b,w) member) hit phys"
        assert old.encode() in body
        body=body.replace(old.encode(),new.encode())
    target=BASE/"lean_suite"/("Main_"+prefix+"Accepted.lean")
    if write and (not target.exists() or target.read_bytes()!=body):target.write_bytes(body)
    assert target.read_bytes()==body
    return records

if __name__=="__main__":
    import sys
    print(len(generate(True,band=True)) if sys.argv[1:]==["--band"] else len(generate(True,int(sys.argv[1]) if len(sys.argv)>1 else None)))
