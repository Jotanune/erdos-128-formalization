from coverage_jobs import P,completed,run
from assemble_coverage import assemble
import json,time
def main():
    s=json.loads((P/"job_state.json").read_bytes());assert not s["todo"]
    assemble()
    names=[f"CataloguePassK{n}" for n in range(8)]+["CataloguePassV8","Coverage243","ExecutableCatalogue243"]+json.loads((P/"ledger_modules.json").read_bytes())+json.loads((P/"integration_modules.json").read_bytes())
    for m in names:
        if not completed(m):
            print("checking",m,flush=True);run(m)
if __name__=="__main__":main()

