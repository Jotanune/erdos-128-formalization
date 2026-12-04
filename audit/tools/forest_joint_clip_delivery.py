"""Specialize the clipped-tree checker to the joint family's original cells."""
import json
from hashlib import sha256
from pathlib import Path
import sys
from fractions import Fraction as F
from forest_joint_clip_production import BASE, BLOCK, FOLDER, sectors
from forest_direct_cor_treereceipts import render, ensure
from forest_direct_cor_delivery import check_file

def bundles(i):
    path=FOLDER/f"{i:04}.json"
    if not path.exists():return
    rows=json.loads(path.read_bytes())["groups"]
    chunk=[];cost=0;part=0
    for g in rows:
        work=sum((24+int(t.rsplit(";",1)[1])) if t.startswith(("p:","c:")) else 2 for t in g["tokens"])
        if chunk and cost+work>6200:
            yield f"Main_ForestJointClip{i:04}_{part:02}",chunk
            part+=1;chunk=[];cost=0
        chunk.append(g);cost+=work
    if chunk:yield f"Main_ForestJointClip{i:04}_{part:02}",chunk

def coverage(known):
    original=dict(sectors());matched={};modules={};tokens=0;coincidences=0;boxes=0
    receipts=BASE/"lean_suite/receipts"
    files=list(receipts.glob("Main_ForestJointClip*.json"))
    indices=sorted({int(p.stem.split("JointClip",1)[1].split("_")[0]) for p in files})
    for i in indices:
        for name,groups in bundles(i):
            dec=check_file(name,groups,render)
            if not dec:continue
            modules[name]=dec
            for g in groups:
                e,=g['events']
                assert e in original and original[e]==tuple(tuple(map(F,ab)) for ab in g['box'])
                assert e not in matched
                matched[e]=name
                if e in known:coincidences+=1
                else:
                    boxes+=1;tokens+=sum(not t.startswith('s') for t in g['tokens'])
    return dict(leaves=len(matched)-coincidences,boxes=boxes,terminals=tokens,already_covered=coincidences,
                events=sorted(set(matched)-known),modules=modules)

if __name__=="__main__":
    for i in range(*map(int,sys.argv[1:])):
        for name,rows in bundles(i):ensure(name,rows)
