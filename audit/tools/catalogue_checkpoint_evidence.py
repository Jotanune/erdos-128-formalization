"""Source passages and auditable binary pins for the remaining historical result cards."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from io import BytesIO
from pathlib import PurePosixPath
import re
import struct
import unicodedata
from zipfile import ZipFile
from pypdf import PdfReader
from catalogue_selected_support import SHELF

def sha(data): return sha256(data).hexdigest()
DIRECTORY=SHELF/"01_INVENTARIO/copias"

@lru_cache(maxsize=32)
def archive(lot):
    assert re.fullmatch(r"lote-[0-9]+\.zip",lot)
    return ZipFile(DIRECTORY/lot)

def identity(ref):
    lot,path,pin,size=(ref[k] for k in ("lote","ruta","sha256","bytes"))
    p=PurePosixPath(path)
    assert not p.is_absolute() and ".." not in p.parts
    assert all(v.lower()!="nexus_region4" and not v.lower().startswith("round4_") for v in p.parts)
    return lot,path,pin,size

class Objects:
    def __init__(self,old=None):
        self.old=old or {}
        self.found={}

    def check(self,ref):
        lot,path,pin,size=identity(ref)
        key=lot+"!"+path
        if key in self.found:
            assert self.found[key]["sha256"]==pin and self.found[key]["bytes"]==size
            return key
        z=archive(lot);info=z.getinfo(path)
        assert info.file_size==size and not info.flag_bits&1
        # The compressed-byte fingerprint permits a quick independent replay.
        # Decompression is required whenever there is no previous receipt.
        h=sha256()
        with (DIRECTORY/lot).open("rb") as f:
            f.seek(info.header_offset)
            header=f.read(30)
            assert header[:4]==b"PK\x03\x04"
            nl,el=struct.unpack_from("<HH",header,26)
            assert struct.unpack_from("<H",header,8)[0]==info.compress_type
            f.seek(nl+el,1)
            rem=info.compress_size
            while rem:
                part=f.read(min(1024*1024,rem))
                assert part
                h.update(part);rem-=len(part)
        row=dict(archive=lot,member=path,sha256=pin,bytes=size,compressed_bytes=info.compress_size,
                 compression=info.compress_type,compressed_sha256=h.hexdigest(),crc32=f"{info.CRC:08x}")
        if self.old.get(key)!=row:
            test=sha256()
            with z.open(info) as f:
                for part in iter(lambda:f.read(1024*1024),b""):test.update(part)
            assert test.hexdigest()==pin,key
        self.found[key]=row
        return key

@lru_cache(maxsize=128)
def text_object(lot,path):
    raw=archive(lot).read(path)
    try: return raw.decode("utf-8-sig").splitlines()
    except UnicodeDecodeError: return []

@lru_cache(maxsize=16)
def pdf_document(lot,path):
    return PdfReader(BytesIO(archive(lot).read(path)))

@lru_cache(maxsize=256)
def pdf_page(lot,path,num):
    text=pdf_document(lot,path).pages[num-1].extract_text() or ""
    if not text.strip():return {"page":num,"scan":True}
    return dict(page=num,extracted_sha256=sha(text.encode()))

PAGES={
 "LZS35":("EDLSP",[26,27,28]),"LZS38":("EDLSP",[27,28]),"LZST1":("EDLSP",[2,25,26]),
 "LZSC2":("EDLSP",[2,25,26]),"LP01":("LPRBT",[3,4]),"LP02":("LPRBT",[37]),"LP03":("LPRBT",[37,38,39]),
 "LP05":("LSMSR",[9,10,11]),"KQ01":("KPRI",[5]),"KS02":("KPRI",[3]),"KS08":("KPRI",[11,12]),
 "KS12":("KPRI",[14,15]),"KS13":("KPRI",[15]),"KS15":("KPRI",[3]),
 "RT06":("LPR",[9,10,11]),"RT15":("LPR",[2,3,24,25]),"MS01":("MSODD",[2]),
 "MS02":("MSODD",[3,4,5]),"MS04":("MSODD",[4,5,6]),"MS08":("MSODD",[11,12,13,14]),
 "MS09":("MSODD",[12,13,14,15]),"EDM01":("EDP",[1,2,3,4,5]),"EDM02":("EDP",[2,3,4,5]),
 "EDM03":("EDP",[4,5]),"EDM04":("EDP",[5,6]),"BC01":("BCLCD",[1,2]),"BC02":("BCLCD",[1,2]),
 "BC04":("BCLCD",[3,4]),"BC07":("BCLCD",[3,4]),
 "NY02":("NYP",[4,5]),"NY06":("NYP",[6]),"NY07":("NYP",[6,7]),"NY08":("NYP",[7,8,9]),
 "NY13":("NYP",[9,10,11]),"NY16":("NYP",[12]),"NY21":("NYP",[15,16]),
 "B05":("RAZ",[7,8]),"B06":("RAZ",[2,6,7]),"F01":("BMRS",[1,2,3]),
 "RZ05":("RAZ",[10,11,12,13]),"RZ10":("RAZ",[8,9,10]),"RZ11":("RAZ",[16,17,18]),
 "RZ12":("RAZ",[23]),"RZ13":("RAZ",[5,6,9,10]),
}
# Passage retrieval provides a content locator. It carries no inference of
# truth and is never used to promote an archived entry to a public theorem.
STOP=set("para sobre solo como que esta este estando bajo toda todo todos tanto más mismo misma cuyos prueba obtiene usan usar resulta luego lados caso donde según original origen forma puede fuente enunciado identidad fuente condición cantidad caso también pesos grados masa grafo entonces tenemos queda cada todos mitad objetivo entrada perfil condición rama valor".split())
def tokens(text):
    v="".join(c for c in unicodedata.normalize("NFD",text.casefold()) if unicodedata.category(c)!="Mn")
    return set(re.findall(r"(?<![\w/])\d+(?:/\d+|[.,]\d+)?(?![\w/])|[a-z][a-z0-9_]{3,}",v))-STOP

def best_passage(card):
    fields=card["statement_fields"]
    words=tokens(" ".join([fields["nombre"],fields["prueba"],fields["consecuencia"]]))
    weighted=lambda w: 5 if re.fullmatch(r"\d+/\d+",w) else (3 if len(w)>=7 and not w.isdigit() else 1)
    best=None
    for ref in list(card["listed_sources"])+[r for r in fields["auditorias"] if all(z in r for z in ("id","lote","ruta","sha256","bytes"))]:
        lot,path,digest,size=identity(ref)
        if not path.lower().endswith((".md",".txt",".py",".tex",".cjs",".smt2",".m")) or size>1600000:continue
        lines=text_object(lot,path)
        for start in range(0,len(lines),7):
            excerpt="\n".join(lines[start:start+16]);hit=words&tokens(excerpt)
            if len(hit)<4:continue
            score=sum(weighted(t) for t in hit)
            if best is None or score>best[0]:
                best=(score,dict(id=ref["id"],archive=lot,member=path,source_sha256=digest,lines=[start+1,min(len(lines),start+16)],
                    passage_sha256=sha(excerpt.encode()),matching_terms=sorted(hit,key=lambda w:(-weighted(w),w))[:18]))
    return best[1] if best else None

def printed(k,card):
    if k not in PAGES:return None
    ident,nums=PAGES[k]
    ref=next(r for r in card["listed_sources"] if r["id"]==ident)
    lot,path,pin,_=identity(ref)
    return dict(source=ident,sha256=pin,pages=[pdf_page(lot,path,n) for n in nums],
                interpretation="Localizador en la publicación. La formulación ponderada, el ejemplo de refutación o la corrección solicitados por la ficha se cotejan por separado.")
