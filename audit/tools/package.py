import gzip,io,os,subprocess,tarfile,tempfile
from pathlib import Path
from census import OUT,dump,sha
from assemble import DOCS
def sources(folder,job):
    return [folder/(job+".tex"),folder/(job+".bbl"),*sorted((folder/"figures").glob("*.pdf")),*sorted(p for p in (folder/"anc").glob("*") if p.is_file())]
def build_packages(only=None):
    from census import read
    receipts=read(OUT/"build/package-checks.json") if only else {}
    for doc,rel in DOCS.items():
        folder=OUT/rel/"en";job=doc+"_en";src=sources(folder,job)
        archive=folder/("arxiv_"+job+"_source.tar.gz")
        if only and doc!=only:
            old=receipts[doc]
            assert sha(archive)==old["sha256"] and old["members"]=={p.relative_to(folder).as_posix():sha(p) for p in src}
            assert sha(OUT/old["extracted"]/(job+".pdf"))==old["binary"]
            continue
        with archive.open("wb") as fd,gzip.GzipFile(filename="",mode="wb",fileobj=fd,mtime=0) as gz,tarfile.open(fileobj=gz,mode="w") as tf:
            for path in src:
                data=path.read_bytes();info=tarfile.TarInfo(path.relative_to(folder).as_posix());info.size=len(data);info.mode=0o644
                tf.addfile(info,io.BytesIO(data))
        dest=Path(tempfile.mkdtemp(prefix=job+"-",dir=OUT/"build"))
        with tarfile.open(archive) as tf:
            names=[p.relative_to(folder).as_posix() for p in src]
            assert tf.getnames()==names
            for m,name in zip(tf,names):
                assert m.isfile() and ".." not in Path(name).parts and not Path(name).is_absolute()
                p=dest/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(tf.extractfile(m).read());assert sha(p)==sha(folder/name)
        assert not list(dest.rglob("*.bib"))
        unix="/mnt/"+OUT.drive[0].lower()+OUT.as_posix()[2:]
        subprocess.run(["wsl","--cd",unix,"--exec","bash","tools/typeset.sh",dest.relative_to(OUT).as_posix(),job],check=True,timeout=300)
        rebuilt = sha(dest/(job+".pdf"))
        distributed = sha(folder/(job+".pdf"))
        assert rebuilt == distributed, (job,"clean extraction differs",rebuilt,distributed)
        receipts[doc]={"reproduces_distributed_bytes":True,"archive":str(archive.relative_to(OUT).as_posix()),"sha256":sha(archive),"members":{p.relative_to(folder).as_posix():sha(p) for p in src},"extracted":dest.relative_to(OUT).as_posix(),"binary":sha(dest/(job+".pdf"))}
    dump(OUT/"build/package-checks.json",receipts)
if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--only",choices=list(DOCS))
    build_packages(parser.parse_args().only)

