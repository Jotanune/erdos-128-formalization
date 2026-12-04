"""Transcribe the archived centered SDP faces into integer certificate batches."""
import hashlib
import io
import json
import math
import sys
import zipfile
from fractions import Fraction
from pathlib import Path
import numpy as np
from census import OUT, SP, read, sha
from census_physical import array, key, positive_graph

BOOK=OUT/"build/centered-census-tables.json"
PREFIX="Main_CenteredCensusBatch"


# The historical producer used an unstable order for equal-weight coordinates.
# Record the 68 ambiguous pairs so the numerical library never selects a face.
REPAIR_TIES = {
    "098977d09488d1da943f8b85e5b0f66d5445050296d6ac08b091fe70c4e36fab": (8, 9),
    "0b08489625b43388300764fe54814c9d75e71e9515a5ebc642a41d87c82ff253": (9, 12),
    "0cc8134848705dad16e4f44e5748f960449189be8568557ea1927cb55f16e167": (14, 16),
    "0ede443e0556b90bc0dc8dbb840c207feecd68a32024cf12a2a51d2826a65ea2": (8, 9),
    "12535d906363f32f5819561c79830f020598a5852cab8b88a63b4593466de704": (1, 5),
    "12d5a33070dd93d1047a8eaf27fe611c112d7a269bc9260cf058974f4048e4ab": (9, 12),
    "149a560a899263636060cffe32cab0c7b5d329df4cca99f3d4d93fc185320314": (1, 11),
    "1c1f58dd2975a51daf395b4b9a00e5c0b936f42dfce21ad528d06c30b9944ff1": (10, 12),
    "232fb6b2142b8b41d78514690e43eeddb0a1aade10c2c8a11b36a61fdac3864d": (0, 2),
    "2500cdaaca0389c0b48e18c32d6cb6124b7884437ebdc2130a86e65285fb6a37": (2, 4),
    "291f581d2e1df598420a4cb65c51b1c021b28bf4da9a5fb3ca05da3779682543": (12, 13),
    "31be12b815f1afde01debb55a2cfc8c40ecf4956bb3bc7bea1053a91b02132bb": (10, 16),
    "35557ee30e6ef4cba06cb996d1ae144a0576332c1455df8a552938552893922f": (2, 9),
    "3dec6687ab2b5134f342dd6f1c7782a8252ce70e9ac357b7bc0a23138574cdb5": (6, 10),
    "405d7933f869ca1d00f1b8a7e34a20b8d32b4e66123f780f3d8df5367480d372": (3, 8),
    "419636811dff6bfd2ed4006badecb94796ffc495de9b717e640347eb5981f15d": (7, 8),
    "450b09291642dbd7d679221642387f8c0a9eb9bc0d5de01cdbfa5eeee46331b1": (0, 10),
    "4790db297e6661f3f226ee32594d699f41f08cbe9f084bf473fe8963cfa65b87": (6, 10),
    "47d1456c2da367daf6c20e6f3f35359e9e468ae356eb7c141499bbec15d3b866": (11, 12),
    "48b84288ce4e2f8d04b261d52f67f73761b730c94525d51cd1dceae3293cc592": (10, 11),
    "48d3fc8d5adcd952a15bd8ec4de3806473eef22d7d1a0c0be1e62d7e5389c90e": (3, 8),
    "4b7174864d14769337c16bef5d93b06d82b6c1e686b1f5f37dbff15e3a8c5d0b": (0, 5),
    "4f8253f011f0c1133f8e442ee6294fcb1f4f92c5141a5ccff206694fb49645d1": (9, 10),
    "5a89240ae6472ae552cff600397ce8bc4e190b023ffde258aaaf9c3bbbe670ab": (12, 14),
    "5f6510925e61f0708d2c24e195ef749e7ffbe9baf1d4b4750f6b0727013fba41": (6, 8),
    "60e104c2631a8eb5ed77ae48aca78c72bd93d99be19f06811711aa44b0edf89c": (9, 12),
    "6639600f839d6375e37b467ea9b3dc9f2c18eade7dbb1dec1d49ba254b083f55": (1, 5),
    "6a64c0fbe13b69b947513d628a64370bd76901297a48160ffe3bd2a7dba16c1e": (6, 10),
    "6b5361dbd538b28d7e3b494a1dd22886f9b9fafaeace2f619b4b0980b15e7e92": (9, 10),
    "6c40988b3963346ac17cd812bffb950a29b38b3cb0f129fecd48d01447700e98": (6, 8),
    "6d6cb1348cb0ecd189795884998af17671a2b854ee807635a6076d543054262e": (10, 13),
    "72ee6f85ce657664b5be09b49b500842ec0d195a4c001860151399ec2bb6113b": (7, 8),
    "7b9185f8e3e8739038300832b633cb842f1e7c0d2b127337bf8d62b08dc0f37e": (6, 8),
    "7fa87bca5558ed76cd66cde12e0ac0febfc79ce64b0c20db2c107c01e7d67bcd": (6, 8),
    "8b3b88e7a804e9dc2f16f6ae4da31fbb125b0b25211d74895a735cf2bcbb5cd5": (6, 8),
    "8c46c52f4b2755710db43438bedbd5bddc1cd134c185ed8ddea1bb1fcca01d51": (0, 6),
    "8f017a41ef1288e040f56a26434abf8ad493ab1e217c334f1e1d11864ae2b84b": (6, 8),
    "91d2fa52610d4e3c24e9c98b2c2f38a23816fc77332e175c5d5b843c7dcb12cb": (6, 8),
    "9e1925f9537796a0dd1f1fbcd91d13f507995529112650a6d524be035e533db0": (9, 12),
    "9e26282be5b84800a6da5b75d4cfd57b991d726ad3fda02f5448bcfaeb37f696": (8, 19),
    "a2b13db7db6e918415e8c9181cc43704fa512ea1220b40ac3007953a7b562d90": (0, 5),
    "a3eca9f7e4f4a4cadc7b7ce63e9e2e912cee4f8b9eba9bd0aebad90cd94ef362": (6, 8),
    "a9af15540faefcb53ce7d7cb81d79c06bb5828c59cbdff2122ebf003eddb5bfa": (9, 12),
    "aad0b348145b3bcc94c174a9ba048989eec41cec0609f917056a787bdbf95fa0": (6, 10),
    "af73db2f26b6ec65006316e6702718ba6a63a790665c2c8a07f51c74c3188cd5": (3, 8),
    "b5b2c1643518821dd009cbf204342e03bce70360ca1cd01d1732e26d0d4c2f3b": (1, 5),
    "b7e3ec2d8027705809c71de3f10163bc11f2a0385b4b45954cdd8f6579ec718f": (8, 9),
    "b99c7359e87ca46fcc7508f975517b2c1c694bcccaceb5a397de44973c422e9e": (6, 8),
    "bd3573d5796f4204d0a6f80a1cd12f92f1dd4277f41790cf799ebdfbae3f35b2": (6, 8),
    "becd4c03a1a796fc459834868ba5102bcc18f278f19c76f2e03fc8730e05f098": (1, 5),
    "bedada000af5118911c6523b778d38354b5e39469bb05675c1c988b87ff85896": (0, 5),
    "c352790e52584a0a05492303ce84995ecf44512eab5cf2f9490360da202fdf1e": (9, 12),
    "c615649208821770624b4df228327cc77c4c428623589a4bb447030c98f8d11f": (4, 8),
    "c6c098a57bd9a4c2eb284269c72d5d74fb86eabcdd744fea64d5bdd7563bdce7": (0, 5),
    "c9008e98fbafd817d23256bc371560dcddca965e271ad23b20f09bd56000d4eb": (5, 6),
    "d2d4bfceee2554365f4882bc5317fc4f9c9c15b66ea490dcf95c72d0ce99caa4": (1, 5),
    "d5fa6682ed66b7c44614f9f2499d82e35e5b3d5b73b1afc35ca603b680ff14c4": (6, 8),
    "d7a34a5163481f9ab72b2850933e495cf6006a301619213998254d738bb5dae1": (1, 5),
    "d9c83a19d79b04c3343b9c47c9550cc0d75f1b17122145656a2541a8048c5646": (9, 12),
    "da9c140904a902198a6c1e37343ac6dae01fa1fa46a48f45a1ba9e2e735e8335": (0, 5),
    "dab3352e56d6fc52a786da7f48e79b714e881e9c33826665c2e3fd9dff394eca": (6, 8),
    "db103806dfbca23a68870184a4364c64a14cbd9602ae4c364888bcf5c6ba00ac": (3, 8),
    "dbb9607506e49d04799ce31a6d5aca6018f39820c5747df5e49ce5c95ef89c22": (7, 8),
    "dd4ef962c4c0388dab0057f8f947efa834f60f29b585601c66af2a36085d0e33": (8, 9),
    "e3741d80f28e423ebf932601aa9108fd614ebab02a7103190748179d26e6cf99": (1, 5),
    "f3f9ee17a68525fa221377abee503989cf91a87e1da8c4df389a9095fa9d47d2": (0, 5),
    "f8f4806690bc1371cb809b7aa540a5481f4b46c57bd8a081419c41735a3c0c1a": (9, 12),
    "fa83fb4af4f8e0d327242f07afbe0761264fe3b4b1b1c62948f50c472646d9ec": (1, 8),
}

def rows():
    raw=read(SP/"r4_balance.json")+read(SP/"r4_balance_stress.json")+read(SP/"r4_dual_search.json")["rows"]
    bank={key(r["row"]["units"],r["row"]["edges"]):r for r in raw}
    bounds=read(SP/"r4_faces.json")
    assert len(raw)==1731 and len(bounds)==len(bank)==1703 and list(bank)==[t["id"] for t in bounds]
    return bank, {r["id"]:Fraction(r["hi"]) for r in bounds}

def encode(M):
    zigzag=lambda x:2*x if x>=0 else -2*x-1
    rows=[[zigzag(int(x)) for x in row] for row in M]
    bits=max(1,max(v.bit_length() for row in rows for v in row))
    packed=[sum(x<<(bits*j) for j,x in enumerate(row)) for row in rows]
    return f"decode {bits} {len(rows)} "+array(map(hex,packed))

def packet(k,t,hi,z):
    row=t["row"];u=row["units"];masks=positive_graph(row);n=len(u)
    V=z["V"].astype(object);H=z["H"].astype(object);p=int(z["p"])
    ix=[j for j in range(n) if j!=p];a=np.array([u[j] for j in ix],dtype=object)
    assert H.shape==V.shape==(n-1,n-1)
    if t["batch"]=="HS":
        b,c=sorted(range(len(a)),key=lambda i:a[i])[-2:]
        scale,s=10**12,10**24
    else:
        ordered=sorted(range(len(a)),key=lambda i:(a[i],i))
        ambiguous=len(a)>2 and a[ordered[-2]]==a[ordered[-3]]
        assert ambiguous==(k in REPAIR_TIES)
        b,c=REPAIR_TIES[k] if ambiguous else ordered[-2:]
        assert b!=c and sorted((a[b],a[c]))==[a[ordered[-2]],a[ordered[-1]]]
        scale,s=10**9,10**16
    factor=2*int(a[b])*int(a[c])
    D=factor*scale;R=V*factor;change=u[p]**2*scale-int(a@V@a)
    R[b,c]+=change;R[c,b]+=change
    assert np.all(R==R.T) and np.all(R.diagonal()==D) and int(a@R@a)==D*u[p]**2
    T=np.zeros((n,n),dtype=object)
    T[np.ix_(ix,ix)]=R*u[p]**2
    col=-(R@a)*u[p]
    T[ix,p]=col;T[p,ix]=col
    denom=D*u[p]**2
    T[p,p]=denom
    common=math.gcd(denom,*(abs(int(e)) for e in T.flat))
    T//=common;denom//=common
    assert np.all(T@np.array(u,dtype=object)==0) and np.all(T.diagonal()==denom)
    residual=s*T[np.ix_(ix,ix)]-denom*(H@H.T)
    assert np.all(2*residual.diagonal()>=np.abs(residual).sum(axis=1)),k
    edge_price=sum(u[i]*u[j]*(denom+T[i,j]) for i,j in row["edges"])
    assert Fraction(int(edge_price),sum(u)**2*denom)==hi<Fraction(7,100),k
    F=np.zeros((n,n),dtype=object);F[np.ix_(ix,ix)]=H
    root="⟨"+array(u)+","+array(map(hex,masks))+"⟩"
    return f"⟨{root},{p},{denom},{s},({encode(T)}),({encode(F)})⟩"

def groupings(bank):
    heavy=[k for k,t in bank.items() if len(t["row"]["units"])>=90]
    light=[k for k in bank if k not in heavy]
    chunks=[heavy[:1]]+[heavy[j:j+4] for j in range(1,len(heavy),4)]
    current=[];work=0
    for k in light:
        cost=len(bank[k]["row"]["units"])**3
        if current and (work+cost>850000 or len(current)==150):
            chunks.append(current);work=0;current=[]
        current.append(k);work+=cost
    if current: chunks.append(current)
    return chunks

def emit(lots=None, write=True):
    bank,bounds=rows()
    chunks=groupings(bank)
    record=[]
    with zipfile.ZipFile(SP/"r4_faces.zip") as base, zipfile.ZipFile(SP/"r4_hs_factors.zip") as hs:
        for index,chunk in enumerate(chunks):
            if lots is not None and index not in lots: continue
            mod=PREFIX+f"{index:03}"
            names="SparseHalfSuite.CenteredCensus.Batch"+str(index)
            lines=["import Main_CenteredCensusData","namespace "+names,"open SparseHalfSuite.CenteredCensus","set_option maxRecDepth 8192"]
            refs=[]
            for j,k in enumerate(chunk):
                t=bank[k]
                with np.load(io.BytesIO((hs if t["batch"]=="HS" else base).read(k)),allow_pickle=False) as z:
                    cert=packet(k,t,bounds[k],z)
                lines.append("-- "+k)
                lines.append(f"def entry{j} : Witness := "+cert)
                refs.append(f"entry{j}")
            lines.extend(["def book : Array Witness := "+array(refs),
                          f"theorem accepted : (book.size == {len(chunk)} && book.all (fun c=>decide (IntegerChecks c)))=true := by native_decide",
                          "end "+names,"#print axioms "+names+".accepted",""])
            path=OUT/"lean_suite"/(mod+".lean")
            source="\n".join(lines).encode()
            if write:
                if not path.exists() or path.read_bytes()!=source:path.write_bytes(source)
            else: assert path.read_bytes()==source,path
            record.append(dict(index=index,name=mod,scope=names,rows=chunk,count=len(chunk),source=sha(path)))
    if lots is None:
        if write: BOOK.write_bytes((json.dumps(record,indent=2)+"\n").encode())
        else: assert read(BOOK)==record
    return record

if __name__=="__main__":
    if sys.argv[1:]==["all"]: print("emitted",len(emit()),"groups")
    else:
        for r in emit({int(x) for x in sys.argv[1:]}): print(r["name"],r["count"],r["source"])
