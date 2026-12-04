from coverage_jobs import P,completed,run
import subprocess,sys,json,time,os
def main():
    start=time.monotonic()
    for name in ("gram_family.py","split_grams.py","remaining_prices.py"):
        subprocess.run([sys.executable,"-B",name],cwd=P,check=True,timeout=140)
    names=json.loads((P/"gram_modules.json").read_bytes())+["CoverageGlue"]
    for m in names:
        if not completed(m):
            print("checking",m,flush=True);run(m)
    print("Gram phase",time.monotonic()-start,flush=True)
if __name__=="__main__":main()

